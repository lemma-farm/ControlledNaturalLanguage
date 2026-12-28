'use strict';
// Generate a local navigation index only. Never copy logs or source strings
// into the published tree. The links resolve inside this private checkout.
const fs=require('node:fs'),path=require('node:path');
const {file}=require('./build.cjs');
const summary=require('./results/verified.json'),manifest=require('./split.json'),catalog=require('../catalog.json');
const escape=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const base=file('.local');
const link=(p,label)=>{
 const physical=p.split(/[?#]/)[0];if(!fs.existsSync(path.resolve(base,physical)))throw Error('Missing local evidence '+physical);
 return '<a href="'+escape(p)+'">'+escape(label)+'</a>';
};
const lines=[`<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Private verification · Controlled mathematics</title><style>
*{box-sizing:border-box}body{max-width:1220px;margin:auto;padding:32px 4% 80px;background:#faf9f5;color:#182f33;font:16px/1.6 system-ui}a{color:#145e57;text-underline-offset:3px}h1,h2{font-family:Georgia,serif;font-weight:normal;line-height:1.15}h1{font-size:38px}h2{font-size:27px;margin-top:38px}p{max-width:85ch}table{width:100%;border-collapse:collapse;font-size:14px}td,th{border-bottom:1px solid #ccd8d4;text-align:left;vertical-align:top;padding:12px 10px}td a{display:inline-block;margin-right:12px}th{font-size:13px;color:#365b57}tr:hover{background:#e8f1ed}.scroll{overflow:auto}small{color:#547069}code{overflow-wrap:anywhere}pre{padding:15px;overflow:auto;background:#edf3f0}</style></head>
<body><small>Private checkout · Keep this file and its evidence on this computer</small><h1>From controlled source to checked Lean</h1>
<p>All ${summary.readings} typed readings regenerate the checked drafts. The recording companions exit successfully. Lean reports ${summary.open.toLocaleString('en-US')} remaining goals across both versions of 50 arguments. No proof is closed. Review the ${summary.disclosedCaveats} modeling caveats in ${summary.documentsWithCaveats} records before relying on the mathematical interpretation.</p>
<p>The original automatic test generated zero complete pairs. On independently authored typed inputs, nine of 16 held-out documents passed both readings on their first attempt. The other seven passed after input repairs. Earlier work had seen the corpus. The new evaluation froze changes before opening each subsequent group.</p>
<p>${link('../Local-reader.html?left=typed&right=lean#U03.T01','Offline reader')} · ${link('../evaluation/translate.html','Executable translator')} · ${link('../evaluation/index.html','Results and mapping rules')} · ${link('../evaluation/README.md','Reproduction commands')} · ${link('../evaluation/results/verified.json','Verified counts')} · ${link('../evaluation/results/test-first.json','Frozen first test')}</p>
<p>Choose a title to inspect its complete source. In the reader, choose <b>Typeset</b> for the mathematical presentation or <b>Save .cnl</b> for the exact compiler input. Each report lists goal targets, local contexts and source ranges. A draft can have open goals even when its companion has succeeded.</p>
<details><summary>Repeat the local checks from the repository root</summary>
<pre>node evaluation/verify.cjs
node evaluation/test.cjs
node evaluation/bundle.cjs --check
python3 scripts/serve-private.py</pre>
<p>Open <a href="http://127.0.0.1:4187/?local=1&amp;formal=1&amp;left=typed&amp;right=lean#U03.T01">the private reader on this machine</a>. Run Lean only in the authorized remote HumanProof package. The precise build commands and the split are in the reproduction guide.</p></details>`];
for(const stage of ['development','validation','test-repaired']){
 const study=require('./results/'+stage+'.json'),ids=manifest[stage.replace('-repaired','')];
 lines.push('<h2>'+({development:'Development',validation:'Validation','test-repaired':'Final test with repairs'}[stage])+' · '+ids.length+' documents</h2><div class="scroll"><table><thead><tr><th>Author record</th><th>Base reading</th><th>Expanded reading</th></tr></thead><tbody>');
 for(const id of ids){
  const pair=study.documents[id],detail=require('../.local/formal/'+id+'.json');
  const label=stage==='test-repaired'?(study.remediation.changed.includes(id)?'Repaired input':'Unchanged first input'):'';
  const inspect=mode=>'../Local-reader.html?left='+mode+'&right=lean#'+id+'.T01';
  lines.push('<tr><td><strong>'+link(inspect('typed'),id+' · '+catalog.find(x=>x.id===id).title)+'</strong><br>'+link('formal/'+id+'.json','Annotation')+(label?link('first-test/'+id+'/source.json',label):'')+'<small>'+(detail.gaps?.length||0)+' caveats</small></td>');
  for(const key of ['base','expanded']){
   const rec=pair[key],prefix='runs/'+stage+'/'+id+'/'+key,log='checks/'+rec.run+'/reports/'+rec.directory+'/';
   lines.push('<td>'+link(inspect(key==='base'?'typed':'expandedTyped'),rec.goals+' open goals')+'<br>'+[link(prefix+'.cnl','CNL'),link(prefix+'.lean','Draft'),link(prefix+'.json','Spans'),link(log+'companion.lean','Companion'),link(log+'draft.json','Native log'),link(log+'companion.json','Build log'),link(log+'report.json','Report')].join(' ')+'</td>');
  }
  lines.push('</tr>');
 }
 lines.push('</tbody></table></div>');
}
fs.writeFileSync(file('.local','Verification.html'),lines.join('\n')+'</body></html>\n');
console.log('Indexed 100 checked programs and their local evidence.');
