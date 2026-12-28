'use strict';
// Run next to translate.cjs and the example inputs, with the CNL checkout at CNL_ROOT if needed.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {parse,compile,root}=require('./translate.cjs');
const files=[
 ['Sign',require('./Sign.json'),true,[]],
 ['Mixed',require('./Mixed.json'),false,[]],
 ['Reflexive',require('./Reflexive.json'),true,[]],
 ['Deferred',require(path.join(root,'proofs/U03.json')),false,require(path.join(root,'definitions/U03.json'))]
];
for(const [name,input,auto,defs] of files){
 const generated=compile(parse(input,defs),{auto});
 assert.equal(generated.lean,fs.readFileSync(path.join(__dirname,name+'.lean'),'utf8'),name);
 assert.doesNotMatch(generated.lean,/\b(sorry|admit|axiom)\b/);
}
const sign=require('./Sign.json');
const renamed={statement:sign.statement.map(s=>s.replace(/\bp\b/g,'r').replace(/\bq\b/g,'s')),body:sign.body.map(s=>s.replace(/\bp\b/g,'r').replace(/\bq\b/g,'s'))};
const out=compile(parse(renamed),{auto:true}).lean;
assert.match(out,/\(r : ℝ\) \(s : ℝ\) \(cnl1 : \(r < s\)\)/);
assert.match(out,/have cnl2 : \(\(r - s\) < 0\)/);
const reverse={...sign,body:['Then $q-p>0$.']};
assert.match(compile(parse(reverse)).lean,/have cnl2 : \(\(q - p\) > 0\)/);
console.log('PASS: all four generated fixtures match byte-for-byte, sign binders and expression respond to edits.');
