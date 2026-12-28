'use strict';
// Exhaustive finite arithmetic for R07.X12, independent of the draft or its annotations.
const assert=require('node:assert/strict');
const p=7,I=[0],J=[0,1,2,3,4],K=J.slice();
const values=new Set();
for(const x of I)for(const y of J)for(const z of K)values.add([x,(y+z)%p].join(','));
const all=Array.from({length:p},(_,i)=>i),supports=[];
for(const x of all)for(const y of all)for(const z of all){
 if(x===0&&(y+z)%p===0&&(x||y||z))supports.push([x,y,z].flatMap((t,i)=>t?[i]:[]));
}
assert.deepEqual(supports,Array(6).fill([1,2]));
const k=[I.length,J.length,K.length];
assert(Math.min(...k)+Math.max(...k)<p);
const lower=k[0]*(k[1]*k[2]-(k[1]-1)*(k[2]-1));
assert.equal(values.size,7);assert.equal(lower,9);
assert(values.size<lower);
console.log('R07: 25 inputs, 7 distinct outputs. Six nonzero kernel vectors all have support {2,3}. The proposed bound is 9.');
