'use strict';
const assert=require('node:assert/strict'),given=require('./split.json');
let state=2105899358;
const groups={seed:state,development:[],validation:[],test:[]};
for(const [key,n,d,v] of [['U',18,6,6],['G',16,6,5],['R',16,5,6]]){
 const a=Array.from({length:n},(_,i)=>key+String(i+1).padStart(2,'0'));
 for(let i=n-1;i>0;i--){
  state=(Math.imul(1664525,state)+1013904223)>>>0;
  const j=Math.floor(state/2**32*(i+1));[a[i],a[j]]=[a[j],a[i]];
 }
 groups.development.push(...a.slice(0,d));groups.validation.push(...a.slice(d,d+v));groups.test.push(...a.slice(d+v));
}
assert.deepEqual(groups,given);console.log('Fixed split verified, 17 development, 17 validation and 16 test documents.');
