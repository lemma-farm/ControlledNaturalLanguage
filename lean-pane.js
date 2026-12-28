'use strict';
// This is a projection of the checked-in code, not a second Lean generator.
// The address map may split a line, span several lines, or emit nothing.
const LeanPane = (() => {
  const file='Bolzano.lean';
  const unavailable='No mapped Human Lean translation is available for this selection. The current example is U03, Bolzano’s intermediate value theorem.';
  const label='Expanded CNL · 27 open goals';
  function check(condition,message){if(!condition)throw Error(message);}
  function prepare(doc,map,code){
    check(map?.lean===file&&typeof code==='string'&&code.length&&map.code===code,
      'The Lean file differs from its alignment. Reload after regenerating the translation.');
    check(Array.isArray(map.rows)&&map.rows.length===doc.steps.length,'The alignment has a different number of clauses.');
    const lines=code.split('\n'),starts=[0];
    for(let i=1;i<lines.length;i++)starts.push(starts[i-1]+lines[i-1].length+1);
    const byId=new Map(),parts=lines.map(()=>[]);
    for(const row of map.rows){
      const step=doc.byId.get(row.id);
      check(step&&doc.steps[byId.size]===step&&!byId.has(row.id)&&step.text===row.text&&step.cnl===row.cnl&&
        step.section===row.section&&(step.after??null)===(row.after??null),
        'The alignment is out of date for this reading.');
      check(row.verified===true&&Array.isArray(row.lines)&&Array.isArray(row.ranges),
        'The alignment contains an unverified clause.');
      check(row.lines.every(n=>Number.isSafeInteger(n)&&n>=1&&n<=lines.length),
        'The alignment points outside the current file.');
      const seen=new Set();
      for(const r of row.ranges){
        const {start,end,line}=r;
        check(Number.isSafeInteger(start)&&Number.isSafeInteger(end)&&row.lines.includes(line)&&
          start>=starts[line-1]&&start<end&&end<=starts[line-1]+lines[line-1].length&&
          !/[\uDC00-\uDFFF]/.test(code[start])&&!/[\uDC00-\uDFFF]/.test(code[end]||''),
          'A mapped span does not match the indicated Lean line.');
        seen.add(line);
        parts[line-1].push({start,end,step});
      }
      check(row.lines.every(n=>seen.has(n)),'A line has no matching source span.');
      byId.set(row.id,row);
    }
    // Partition intervals so shared source text occurs just once, even if two
    // different atoms refer to the same part of a declaration.
    const fragments=parts.map((ranges,i)=>{
      const cuts=[...new Set([starts[i],starts[i]+lines[i].length,...ranges.flatMap(r=>[r.start,r.end])])].sort((a,b)=>a-b);
      return cuts.slice(1).map((end,j)=>{
        const start=cuts[j],owners=[...new Set(ranges.filter(r=>r.start<=start&&r.end>=end)
          .sort((a,b)=>(a.end-a.start)-(b.end-b.start)||a.step.index-b.step.index).map(r=>r.step))];
        return {start,end,owners};
      });
    });
    return {status:'ready',code,byId,fragments};
  }
  async function load(doc,offline){
    const mapPath='experiments/roundtrip.json',filePath='experiments/'+file;
    async function read(path,isJSON){
      if(offline){
        const stored=globalThis.localRecords?.[path];
        check(stored!==undefined,'This offline edition does not include the mapped Lean files.');
        return stored;
      }
      const response=await fetch(path,{cache:'no-store'});
      check(response.ok,'Could not load '+path+' ('+response.status+').');
      return isJSON?response.json():response.text();
    }
    try{
      const [map,code]=await Promise.all([read(mapPath,true),read(filePath,false)]);
      return prepare(doc,map,code);
    }catch(error){return {status:'error',reason:error.message};}
  }
  function render(paper,state,docID){
    paper.classList.add('lean-paper');
    if(state.status!=='ready'){
      const box=document.createElement('div');box.className='empty lean-empty';
      const title=document.createElement('h3');
      title.textContent=state.status==='loading'?'Loading Human Lean…':'Human Lean unavailable';
      box.append(title);
      if(state.reason){const note=document.createElement('p');note.textContent=state.reason;box.append(note);}
      if(state.status==='unavailable'){
        const jump=document.createElement('a');jump.href='#U03.03';jump.textContent='Open the U03 example →';box.append(jump);
      }
      paper.replaceChildren(box);return;
    }
    const pre=document.createElement('pre'),code=document.createElement('code');
    pre.className='lean-source';pre.setAttribute('aria-label','Human Lean · '+file);
    for(const [i,parts] of state.fragments.entries()){
      // A trailing newline is already present in the preceding line.
      if(i===state.fragments.length-1&&!parts.length)continue;
      const line=document.createElement('span');line.className='lean-line';line.dataset.line=i+1;
      for(const {start,end,owners} of parts){
        const el=document.createElement('span'),s=owners[0];
        el.textContent=state.code.slice(start,end);
        if(s){
          el.className='unit lean-range'+(s.after?' addition':'');
          el.dataset.i=s.index;el.dataset.indices=owners.map(x=>x.index).join(' ');
          el.dataset.atom=docID+'.'+s.id;el.dataset.sentence=s.sentence||s.id;
          el.dataset.op=s.op;el.dataset.start=start;el.dataset.end=end;
          if(s.after)el.dataset.after=docID+'.'+s.after;
          el.title=owners.map(x=>docID+'.'+x.id).join(' · ')+' · Lean line '+(i+1)+(owners.length>1?' · Click again to cycle':'');
        }else{
          el.className='lean-scaffold';
          el.title='Generated scaffolding · no aligned clause';
        }
        line.append(el);
      }
      if(i<state.fragments.length-1)line.append('\n');
      code.append(line);
    }
    pre.append(code);paper.replaceChildren(pre);
  }
  function describe(state,step){
    if(state?.status!=='ready')return '';
    if(!step)return file+' · Gray text is generated scaffolding.';
    const row=state.byId.get(step.id);
    if(!row?.ranges.length)return step.id+' · No Human Lean emitted for this clause.';
    const numbers=[...new Set(row.lines)].sort((a,b)=>a-b);
    return step.id+' · '+(numbers.length===1?'Line ':'Lines ')+numbers.join(', ')+
      (row.holes?.length?' · '+row.holes.length+' unresolved '+(row.holes.length===1?'slot':'slots'):'');
  }
  return {file,label,unavailable,prepare,load,render,describe};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=LeanPane;
