'use strict';

(() => {
  const $ = id => document.getElementById(id);
  const el = (tag, text, cls) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (cls) node.className = cls;
    return node;
  };
  function link(text, href, cls) {
    const a = el('a', text, cls);
    a.href = href;
    return a;
  }
  const short = id => String(id).replace(/^U03\./, '');
  const full = id => 'U03.' + short(id);
  const mainURL = id => './?left=cnl&right=lean#' + (id ? full(id) : 'U03');
  const rowNodes = new Map(), lineNodes = new Map(), byId = new Map(), byLine = new Map();
  let projection, rows, lines, starts, verifiedCount, active, selectedLine, dataVersion, announcementTimer;
  const showExtras = () => $('extras').checked;
  const visible = () => rows.filter(row => !row.after || showExtras());
  const isAddition = row => Boolean(row.after);
  const category = row => row.after ? 'Editorial' :
    ({statement:'Statement', body:'Proof', proof:'Proof', name:'Theorem', commentary:'Commentary'})[row.section] || row.section;

  function math(node, text, hints = []) {
    const tokens = /\$\$([\s\S]*?)\$\$|\$([^$]+?)\$/g;
    let pos = 0;
    function plain(end) {
      for (const hint of hints) {
        if (hint.start < pos || hint.end > end || text.slice(hint.start, hint.end) !== hint.wording) continue;
        node.append(text.slice(pos, hint.start), el('mark', hint.wording));
        pos = hint.end;
      }
      node.append(text.slice(pos, end));
      pos = end;
    }
    for (const match of text.matchAll(tokens)) {
      plain(match.index);
      const span = el('span');
      katex.render(match[1] ?? match[2], span, {displayMode: match[1] !== undefined, throwOnError:false, trust:false});
      node.append(span);
      pos += match[0].length;
    }
    plain(text.length);
  }

  function rangeLabel(numbers) {
    const groups = [];
    for (const n of [...new Set(numbers)].sort((a,b) => a-b)) {
      const last = groups.at(-1);
      if (last && last[1]+1 === n) last[1] = n;
      else groups.push([n,n]);
    }
    return groups.map(([a,b]) => a===b ? 'L'+a : 'L'+a+'–'+b).join(', ');
  }

  function renderRow(row) {
    const node = link('', '#'+full(row.id), 'row' + (row.after ? ' addition' : ''));
    node.dataset.row = full(row.id);
    const meta = el('span', undefined, 'meta');
    const label = el('b', full(row.id));
    const section = el('span', category(row));
    meta.append(label, section);
    if (row.hints.length) meta.append(el('span','Hint','warning'));
    if (row.holes.length) meta.append(el('span','Gap','warning'));
    meta.append(el('span',rangeLabel(row.lines) || 'No line','range'));
    const pair = el('span',undefined,'columns pair');
    for (const [field,title] of [['text','Natural language'],['cnl','Controlled English']]) {
      const cell = el('span');
      cell.append(el('span', title + '. ', 'sr'));
      math(cell,row[field],field==='cnl' ? row.hints : []);
      pair.append(cell);
    }
    node.append(meta,pair);
    rowNodes.set(row.id,node);
    $('rows').append(node);
  }

  function renderLine(text,n) {
    const node = link('', '#L'+n, 'line');
    node.dataset.line = n;
    const mapped = byLine.get(n);
    if (mapped?.length) {
      node.dataset.map = mapped.map(row => full(row.id)).join(' ');
      node.title = 'Linked to '+node.dataset.map;
    } else node.title = 'No linked clause';
    const number = el('span',n,'num');
    number.setAttribute('aria-hidden','true');
    const content = el('code');
    node.setAttribute('aria-label','Line '+n+'. '+text+(mapped?.length ? '. '+node.title : ''));
    paintCode(content,text,n,[]);
    node.append(number,content);
    $('code').append(node);
    lineNodes.set(n,node);
  }

  function paintCode(content,text,n,ranges) {
    content.replaceChildren();
    const start=starts[n-1];
    const cuts=[...new Set(ranges.flatMap(r=>[r.start-start,r.end-start]))].sort((a,b)=>a-b);
    function write(a,b,cls='') {
      if (a===b) return;
      const stops=[a,...cuts.filter(x=>x>a && x<b),b];
      for (let j=0;j<stops.length-1;j++) {
        const pos=stops[j],end=stops[j+1];
        const selected=ranges.some(r=>r.start<=start+pos && r.end>=start+end);
        const value=text.slice(pos,end);
        content.append(selected||cls ? el('span',value,cls+(selected?' precise':'')) : value);
      }
    }
    const pieces = /--.*$|\b(?:Hint|import|open|scoped|set_option|example|by|declarative|have|let|fun|rcases|with|choose|conclude|exact|show|from|def|theorem|obtain|assume|case|intro|sorry|admit)\b/g;
    let p=0;
    for (const m of text.matchAll(pieces)) {
      const token=m[0];
      write(p,m.index);
      write(m.index,m.index+token.length,token.startsWith('--')?'cm':/^(sorry|admit)$/.test(token)?'hole':'kw');
      p=m.index+token.length;
    }
    write(p,text.length);
  }

  function reveal(container,node,center=false) {
    if (!node || node.hidden) return;
    const box=container.getBoundingClientRect(), rect=node.getBoundingClientRect();
    if (center || rect.top < box.top || rect.bottom > box.bottom) {
      const inset=Math.max(0,(container.clientHeight-rect.height)/2);
      container.scrollTop+=rect.top-box.top-inset;
    }
  }

  function description(node,label,text) {
    const p=el('p');
    p.append(el('b',label+'  '),text);
    node.append(p);
    return p;
  }
  function linkList(node,label,items) {
    if (!items.length) return;
    const p=el('div',undefined,'links');
    p.append(el('b',label),...items);
    node.append(p);
  }
  function details(matches,nums) {
    const box=$('details');
    const head=el('div',undefined,'details-head');
    const title=selectedLine?'L'+selectedLine:full(active.id);
    const count=matches.length;
    const status=count && matches.every(row=>row.verified===true)
      ? 'Round trip matched' : count ? 'Round trip unverified' : 'No mapped clause';
    head.append(el('strong',title),el('span',status));
    if (active && !selectedLine && active.page) head.append(el('small','PDF p. '+active.page));
    if (active) head.append(link('Read CNL & Lean ↗',mainURL(active.id)));
    box.replaceChildren(head);
    if (selectedLine) {
      linkList(box,'Linked clauses',matches.map(row=>link(full(row.id),'#'+full(row.id))));
      if (!count) description(box,'Unmapped line','This line is in the generated file but has no entry in the clause map.');
    } else {
      linkList(box,'Lean lines',nums.map(n=>link('L'+n,'#L'+n)));
      if (!nums.length) description(box,'No emitted line','The map retains this clause without a Lean line.');
      if (active.after) linkList(box,'Inserted after',[link(full(active.after),'#'+full(active.after))]);
      else linkList(box,'Insertions',rows.filter(r=>r.after===active.id).map(r=>link(full(r.id),'#'+full(r.id))));
    }
    const projected=projection.rows.filter(r=>selectedLine ? r.line===selectedLine : r.owners.includes(active.id));
    for(const row of projected){
      const p=description(box,'From Human Lean · '+row.id,'');
      p.className='canonical';math(p,row.cnl);
      p.append('  ',link('L'+row.line,'#L'+row.line));
    }
    for(const goal of projection.goals.filter(g=>nums.includes(g.line))){
      const p=description(box,'Open goal · '+goal.id,'');
      p.className='pending-goal';math(p,'$'+goal.tex+'$');
    }
    for(const note of projection.notes.filter(h=>nums.includes(h.line))){
      description(box,'Inert Hint',note.value+' The extracted goal state was identical before and after this line.').className='prose-hint';
    }
    for (const row of matches) {
      const prefix=count>1 ? full(row.id)+' · ' : '';
      if (row.actions.length) description(box,prefix+'Actions',row.actions.join(' · '));
      if (row.holes.length) description(box,prefix+'CNL gaps',row.holes.join(' · ')).className='warning';
      for (const hint of row.hints) {
        const p=description(box,prefix+'Advisory hint','');
        p.append(link(hint.wording,'#'+full(row.id)), ' · CNL offsets ['+hint.start+', '+hint.end+') · No hypothesis is added.');
      }
    }
    const audit=el('details');
    audit.append(el('summary','Logic, metadata & reverse lookup'));
    const logical=nums.filter(n=>lines[n-1].split('--')[0].trim());
    const comments=nums.filter(n=>lines[n-1].includes('--'));
    linkList(audit,'Lean code',logical.map(n=>link('L'+n,'#L'+n)));
    linkList(audit,'Comment metadata',comments.map(n=>link('L'+n,'#L'+n)));
    for (const row of matches) {
      const ranges=(row.ranges || []).filter(r=>!selectedLine || selectedLine===r.line);
      linkList(audit,full(row.id)+' · Lean offsets',ranges.map(r=>link('L'+r.line+' ['+r.start+', '+r.end+')','#L'+r.line)));
      const names={text:'source',cnl:'CNL',expanded:'expanded source',expandedCnl:'expanded CNL'};
      const spans=Object.entries(row.spans || {}).map(([mode,r])=>names[mode]+' ['+r.start+', '+r.end+')');
      if (spans.length) description(audit,full(row.id)+' · Reading offsets',spans.join(' · '));
    }
    description(audit,'Offsets','Positions count UTF-16 units from zero, including the start and excluding the end. Hint positions are relative to the controlled clause.');
    description(audit,'Logical content','Lean statements and proof steps express the proposed argument. Hints, IDs and comments record how it was produced. They do not prove obligations.');
    description(audit,'Reverse lookup','Selecting a line finds every row whose generated line list contains it. A shared line can lead back to several clauses. The English pairs on this page come from the generated map.');
    description(audit,'From Human Lean','The independent projection reads typed parameters, assumptions, terms and scoped commands directly from the Lean file. Its 37 controlled clauses can differ from the editorial wording. Shared Lean ranges link them to the author. A literal Hint keeps the source prose separate.');
    description(audit,'Reconstruction','The reverse parser reads the generated Lean. A presentation recipe retains the English phrasing and notation, while references to Lean tokens restore names, numbers and operators. The test compares the reconstructed controlled clauses with the originals and recompiles them to compare the parsed Lean logic.');
    description(audit,'Round trip',verifiedCount+' of '+rows.length+' rows matched in the generated map. This checks linkage, independently of whether Lean can close the proof.');
    const data=el('p');
    data.append(link('View generated map','experiments/roundtrip.json'),' · Version '+dataVersion);
    data.append(' · ',link('Presentation recipe','experiments/presentation.json'),' · ',link('Reverse parser','experiments/reverse.cjs'),' · ',link('Round-trip test','experiments/roundtrip.cjs'));
    data.append(' · ',link('Lean-first projection','experiments/projection.json'),' · ',link('Native extraction','experiments/Bolzano.surface.json'),' · ',link('Generator','experiments/project.cjs'));
    audit.append(data);
    const credit=el('p');
    credit.append(link('Jiří Lebl, Basic Analysis I',$('origin').href),' · Retypeset source, controlled English and editorial additions under ',link('CC BY-SA 4.0','https://creativecommons.org/licenses/by-sa/4.0/'),'.');
    audit.append(credit);
    audit.open=Boolean(box.dataset.open);
    audit.addEventListener('toggle',()=>{ if (audit.isConnected) box.dataset.open=audit.open?'1':''; });
    box.append(audit);
    box.scrollTop=0;
    $('announce').textContent=title+'. '+status+'. '+(selectedLine ? count+' linked clauses.' : rangeLabel(nums) || 'No linked line.');
  }

  function select(hash,forceScroll=false) {
    const ref=hash.replace(/^#/,'');
    const line=/^L(\d+)$/.exec(ref);
    selectedLine=line && lineNodes.has(Number(line[1])) ? Number(line[1]) : null;
    const linked=selectedLine ? byLine.get(selectedLine) || [] : [byId.get(short(ref)) || rows[0]];
    active=linked[0];
    if (linked.some(isAddition)) $('extras').checked=true;
    const nums=selectedLine ? [selectedLine] : active.lines;
    for (const r of rows) {
      const node=rowNodes.get(r.id);
      node.hidden=Boolean(r.after && !showExtras());
      node.classList.toggle('linked',linked.includes(r));
      node.classList.toggle('current',!selectedLine && r===active);
      if (!selectedLine && r===active) node.setAttribute('aria-current','location');
      else node.removeAttribute('aria-current');
    }
    for (const [n,node] of lineNodes) {
      if (nums.includes(n) || node.classList.contains('linked')) {
        const ranges=nums.includes(n) ? linked.flatMap(r=>r.ranges.filter(a=>a.line===n)) : [];
        paintCode(node.querySelector('code'),lines[n-1],n,ranges);
      }
      node.classList.toggle('linked',nums.includes(n));
      node.classList.toggle('current',n===selectedLine);
      if (n===selectedLine) node.setAttribute('aria-current','location');
      else node.removeAttribute('aria-current');
    }
    const shown=visible(), i=shown.indexOf(active);
    $('position').textContent=(i<0?'–':i+1)+' / '+shown.length;
    $('prev').disabled=i<=0;
    $('next').disabled=i===shown.length-1;
    $('reader').href=active?'index.html#'+full(active.id):'index.html#U03';
    $('copy').href=selectedLine?'#L'+selectedLine:'#'+full(active.id);
    details(linked,nums);
    if (active) reveal($('rows'),rowNodes.get(active.id),Boolean(selectedLine)||forceScroll);
    if (nums.length) reveal($('code'),lineNodes.get(nums[0]),!selectedLine||forceScroll);
    if (!selectedLine && nums.length) $('code').scrollLeft=0;
  }
  function jump(id) {
    const hash='#'+full(id);
    if (location.hash===hash) select(hash,true);
    else location.hash=hash;
  }
  function advance(step) {
    const shown=visible(), i=shown.indexOf(active);
    const target=shown[i+step];
    if (target) jump(target.id);
  }

  function bind() {
    let resizeTimer;
    window.addEventListener('resize',()=>{
      clearTimeout(resizeTimer);
      resizeTimer=setTimeout(()=>{
        reveal($('rows'),rowNodes.get(active?.id));
        reveal($('code'),lineNodes.get(selectedLine || active?.lines[0]));
      },50);
    });
    window.addEventListener('hashchange',()=>select(location.hash));
    $('extras').addEventListener('change',()=>{
      if (!showExtras() && selectedLine && byLine.get(selectedLine)?.some(isAddition)) {
        const parent=byLine.get(selectedLine).find(isAddition).after;
        jump(parent);
      } else if (!showExtras() && active?.after) jump(active.after);
      else select(location.hash);
    });
    $('prev').onclick=()=>advance(-1);
    $('next').onclick=()=>advance(1);
    $('wrap').onchange=()=>{
      $('code').classList.toggle('wrap',$('wrap').checked);
      reveal($('code'),lineNodes.get(selectedLine || active?.lines[0]),true);
    };
    $('copy').onclick=async e=>{
      e.preventDefault();
      const url=$('copy').href;
      try {
        await navigator.clipboard.writeText(url);
        $('copy').textContent='Copied';
        $('announce').textContent='Link copied.';
        clearTimeout(announcementTimer);
        announcementTimer=setTimeout(()=>$('copy').textContent='Copy link',1800);
      } catch {
        window.prompt('Copy the link to this selection',url);
      }
    };
    $('app').addEventListener('click',event=>{
      const a=event.target.closest('a[href^="#"]');
      if (a && a.id!=='copy' && a.hash===location.hash) {
        event.preventDefault();
        select(a.hash,true);
      }
    });
    $('app').addEventListener('keydown',event=>{
      if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
      const link=event.target.closest('.line,.row');
      if (!link || !['ArrowUp','ArrowDown'].includes(event.key)) return;
      event.preventDefault();
      const amount=event.key==='ArrowDown'?1:-1;
      const next=link.dataset.line ? lineNodes.get(Number(link.dataset.line)+amount) :
        rowNodes.get(visible()[visible().findIndex(r=>full(r.id)===link.dataset.row)+amount]?.id);
      if (next) { next.focus({preventScroll:true}); next.click(); }
    });
  }

  async function load(path) {
    const response=await fetch(path,{cache:'no-cache'});
    if (!response.ok) throw Error(path+' returned HTTP '+response.status);
    return response;
  }
  async function start() {
    const [reading,map,source]=await Promise.all([
      load('experiments/projection.json').then(r=>r.json()),
      load('experiments/roundtrip.json').then(r=>r.json()),
      load('experiments/Bolzano.lean').then(r=>r.text())
    ]);
    if (!map.rows?.length || map.lean!=='Bolzano.lean' || !source.length) throw Error('Missing or incompatible round-trip data.');
    if (typeof map.code==='string' && map.code!==source) throw Error('The Lean file and the generated map are from different builds.');
    if(reading.fingerprint!==map.fingerprint) throw Error('The Lean-first projection is stale.');
    projection=reading;
    dataVersion=map.version;
    if (new URL(map.source).protocol!=='https:') throw Error('Invalid source URL.');
    $('origin').href=map.source;
    starts=[0,...Array.from(source.matchAll(/\n/g),m=>m.index+1)];
    lines=source.split(/\r?\n/);
    if (lines.at(-1)==='') lines.pop();
    rows=map.rows.map(row=>({...row,id:short(row.id),after:row.after?short(row.after):null}));
    for (const row of rows) {
      if (byId.has(row.id) || !Array.isArray(row.lines) || !row.id || typeof row.text!=='string' || typeof row.cnl!=='string')
        throw Error('Invalid row in the clause map.');
      if (!Array.isArray(row.ranges) || row.ranges.some(r=>!row.lines.includes(r.line) || r.start<starts[r.line-1] || r.end>starts[r.line-1]+lines[r.line-1]?.length || r.end<=r.start))
        throw Error('Invalid Lean range for '+full(row.id));
      byId.set(row.id,row);
      for (const n of new Set(row.lines)) {
        if (!Number.isInteger(n) || n<1 || n>lines.length) throw Error('Line outside the Lean file for '+full(row.id));
        if (!byLine.has(n)) byLine.set(n,[]);
        byLine.get(n).push(row);
      }
    }
    if (rows.some(r=>r.after && !byId.has(r.after))) throw Error('Missing insertion anchor.');
    verifiedCount=rows.filter(r=>r.verified===true).length;
    $('score').textContent=verifiedCount+' of '+rows.length+' rows matched on reconstruction, including the title.';
    $('extra-count').textContent='('+rows.filter(isAddition).length+')';
    rows.forEach(renderRow);
    lines.forEach((text,i)=>renderLine(text,i+1));
    bind();
    $('loading').hidden=true;
    $('app').hidden=false;
    select(location.hash,true);
    document.fonts.ready.then(()=>select(location.hash,true));
  }
  start().catch(error=>{
    $('loading').hidden=false;
    $('app').hidden=true;
    $('loading').setAttribute('role','alert');
    $('loading').textContent='The linked reading could not load. '+error.message+' Open this page through the project’s web server and reload.';
  });
})();
