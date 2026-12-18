"use strict";
function check(){let cases=0;for(let b=1n;b<=80n;b++)for(let k=4n*b;k<=4n*b+32n;k++){let low=2n**k;if(low<b*(k+1n))throw Error("tail base");for(let j of [0n,b-1n]){let n=b*k+j;if(low<n+1n)throw Error("tail");cases++}}return {cases}}
console.log(JSON.stringify(check()));
