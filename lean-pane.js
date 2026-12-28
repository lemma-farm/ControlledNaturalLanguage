'use strict';
// This is a projection of the checked-in code, not a second Lean generator.
// The address map may split a line, span several lines, or emit nothing.
const LeanPane = (() => {
  const file='Bolzano.lean';
  const unavailable='No mapped Human Lean translation is available for this selection. U03 has a theorem draft, and U08 has a partial calculation.';
  const label='Expanded CNL · 27 open goals';
  function check(condition,message){if(!condition)throw Error(message);}
  const sources={
    U03:{file,map:'roundtrip.json',label},
    U08:{file:'picard/Picard.lean',map:'picard/reading.json',label:'U08.54–57 only · 24 open goals',partial:true}
  };
  // Each equality belongs to the clause containing its operator. The left
  // endpoint can be inherited from the preceding display. Validate both.
  function picard(doc,map,lines,starts,notes){
    const chain=['54','55','56','57'];
    check(map.input==='proofs/U08.json'&&map.mode==='expandedCnl'&&map.clauses?.length===chain.length&&
      map.links?.length===5&&map.conditions?.length===18&&map.conclusion?.status==='open',
      'The Picard calculation has an unexpected scope.');
    const rows=map.clauses.map((row,i)=>{
      const step=doc.byId.get(chain[i]);
      check(row.id===chain[i]&&step?.cnl===row.cnl&&step.text===row.text,
        'The Picard calculation is out of date for this reading.');
      return {...row,lines:[],ranges:[],links:[]};
    });
    for(const condition of map.conditions){
      const index=lines.findIndex(line=>line.trimStart().startsWith('have '+condition.label+' : '));
      check(index>=0&&condition.status==='open'&&!notes.has(index+1),'An open condition has no unique Lean command.');
      notes.set(index+1,'Open condition · '+condition.reason+' · no linked clause');
    }
    const start=lines.findIndex(line=>line.trim()==='calc')+2;
    check(start>1&&lines[start+map.links.length-1]?.trim()==='conclude','Cannot identify the Picard calculation.');
    notes.set(start+map.links.length,'Open conclusion · no separate source clause');
    let previous;
    for(const [i,link] of map.links.entries()){
      const {left,operator,right}=link.source, n=link.leanLine;
      const row=rows.find(r=>r.id===operator.clause);
      check(row&&link.status==='open'&&link.label==='calc.step'+(i+1)&&n===start+i&&
        lines[n-1]?.includes(' = ')&&operator.source==='='&&operator.clause===right.clause,
        'A Picard equality has no matching Lean command.');
      for(const span of [left,operator,right]){
        const clause=rows.find(r=>r.id===span.clause);
        check(clause&&Number.isSafeInteger(span.start)&&Number.isSafeInteger(span.end)&&span.start>=0&&
          span.start<span.end&&span.end<=clause.cnl.length&&clause.cnl.slice(span.start,span.end)===span.source,
          'A Picard source span differs from the controlled clause.');
      }
      check(!previous||['clause','start','end'].every(k=>previous[k]===left[k]),'The Picard links are disconnected.');
      previous=right;
      const text=lines[n-1],offset=starts[n-1];
      row.lines.push(n);row.links.push(link);
      row.ranges.push({start:offset+text.search(/\S/),end:offset+text.trimEnd().length,line:n});
    }
    check(rows.every(row=>row.lines.length),'An expected Picard clause is missing.');
    return rows;
  }
  function prepare(doc,map,code,id='U03',edition=null){
    const spec=edition||sources[id];
    check(spec&&(spec.partial||map?.lean===spec.file)&&typeof code==='string'&&code.length&&map.code===code,
      'The Lean file differs from its alignment. Reload after regenerating the translation.');
    const steps=spec.base?doc.steps.filter(s=>!s.after):doc.steps;
    if(!spec.partial)check(Array.isArray(map.rows)&&map.rows.length===steps.length,'The alignment has a different number of clauses.');
    const lines=code.split('\n'),starts=[0];
    for(let i=1;i<lines.length;i++)starts.push(starts[i-1]+lines[i-1].length+1);
    const byId=new Map(),parts=lines.map(()=>[]),notes=new Map();
    const rows=spec.partial?picard(doc,map,lines,starts,notes):map.rows;
    for(const row of rows){
      const step=doc.byId.get(row.id);
      check(step&&!byId.has(row.id)&&step.text===row.text&&step.cnl===row.cnl&&
        (spec.partial||steps[byId.size]===step&&step.section===row.section&&(step.after??null)===(row.after??null)),
        'The alignment is out of date for this reading.');
      check((spec.partial||row.verified===true)&&Array.isArray(row.lines)&&Array.isArray(row.ranges),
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
    return {status:'ready',code,byId,fragments,notes,...spec};
  }
  function fromEdition(doc,map,id){
    const file=map.basis+'.lean',label=(map.basis==='base'?'Base':'Expanded')+' · '+(map.check?.compiled?map.check.goals+' open goals':'unchecked draft');
    try{
      return prepare(doc,{...map,lean:file},map.code,id,{file,label,base:map.basis==='base',edition:true});
    }catch(error){return {status:'error',reason:error.message};}
  }
  async function load(doc,offline,id='U03'){
    const mapPath='experiments/'+sources[id].map,filePath='experiments/'+sources[id].file;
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
      return prepare(doc,map,code,id);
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
        const picard=document.createElement('a');picard.href='#U08.54';picard.textContent='Open the U08 calculation →';
        box.append(document.createElement('br'),picard);
      }
      paper.replaceChildren(box);return;
    }
    const pre=document.createElement('pre'),code=document.createElement('code');
    pre.className='lean-source';pre.setAttribute('aria-label','Human Lean · '+state.file);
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
          el.title=state.notes.get(i+1)||'Generated scaffolding · no aligned clause';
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
    if(!step)return state.edition?state.label+' · Generated from typed controlled sentences':state.partial?'Only five equalities are linked. The 18 conditions and conclusion are open.':file+' · Gray text is generated scaffolding.';
    const row=state.byId.get(step.id);
    if(!row?.ranges.length)return step.id+' · No Human Lean emitted for this clause.';
    const numbers=[...new Set(row.lines)].sort((a,b)=>a-b);
    return step.id+' · '+(numbers.length===1?'Line ':'Lines ')+numbers.join(', ')+
      (row.section==='commentary'?' · Verbatim Hint · no change to goals':'')+
      (row.holes?.length?' · '+row.holes.length+' unresolved '+(row.holes.length===1?'slot':'slots'):'');
  }
  return {file,label,sources,unavailable,prepare,load,render,describe,fromEdition};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=LeanPane;
