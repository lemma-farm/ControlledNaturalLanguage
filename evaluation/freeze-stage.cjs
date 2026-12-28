'use strict';
// Freeze scored code separately from reporting and from the private inputs.
// A new stage requires an explicit snapshot, never an overwritten first run.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {execFileSync}=require('node:child_process'),{file,digest}=require('./build.cjs');
const stage=process.argv[2];assert(['validation','test'].includes(stage));
const git=(...args)=>execFileSync('git',args,{cwd:file(),encoding:'utf8'}).trim();
const tracked=['alignment.js','vocabulary.json','parser','experiments/translate.cjs','experiments/ProseHint.lean',
 'experiments/extension/HumanCNL.lean','evaluation/split.json','evaluation/build.cjs','evaluation/language.cjs',
 'evaluation/map.cjs','evaluation/original.cjs','evaluation/lean/GapCheck.lean','evaluation/lean/Batch.lean','evaluation/lean/run.py'];
if(stage==='test')tracked.push('evaluation/authoring.md','evaluation/lean/fast/GapCheck.lean','evaluation/blind.cjs','evaluation/collect.cjs','evaluation/test.cjs','evaluation/freeze.cjs','evaluation/protocol.md','evaluation/freeze-stage.cjs');
const previous=stage==='test'?'validation':'development';
assert(fs.existsSync(file('evaluation','results',previous+'-original.json')));
if(!fs.existsSync(file('evaluation','results',previous+'-inputs.json')))throw Error('Missing previous input audit');
assert(!git('status','--porcelain','--',...tracked),'Commit mapping changes first');
const paths=git('ls-files','--',...tracked).split('\n').filter(Boolean);
const files=Object.fromEntries(paths.map(f=>[f,digest(fs.readFileSync(file(f)))]));
const result={stage,commit:git('rev-parse','HEAD'),files};
fs.writeFileSync(file('evaluation','freeze-'+stage+'.json'),JSON.stringify(result,null,2)+'\n',{flag:'wx'});
console.log(stage,result.commit,paths.length,'files frozen');
