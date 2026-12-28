'use strict';
// This test replays the public translator only. Lean runs separately in the pinned workspace.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const t=require('./translate.cjs');
const file=f=>path.join(__dirname,f);
for(const [name,input,defs,auto] of [
 ['Sign',require('./Sign.json'),[],true],
 ['Mixed',require('./Mixed.json'),[],false],
 ['Reflexive',require('./Reflexive.json'),[],true],
 ['Deferred',require('../proofs/U03.json'),require('../definitions/U03.json'),false]
]){
 const {lean,trace,model}=t.compile(t.parse(input,defs),{auto});
 assert.equal(lean,fs.readFileSync(file(name+'.lean'),'utf8'),name);
 assert.deepEqual({trace,model},JSON.parse(fs.readFileSync(file(name+'.lean.json'),'utf8')),name);
 console.log(name,'matched generated Lean and action trace');
}
