#!/usr/bin/env node
"use strict";
// Public conformance fixtures only; test Node's OpenSSL provider, not DASHI.
// NIST FIPS 180-4, FIPS 202, FIPS 197 Appendix C (2001), GCM example 2;
// RFC 8439 section 2.8.2. No keys from users, no attack or security claim.
const assert=require('node:assert/strict'),C=require('node:crypto');
const hex=s=>Buffer.from(s,'hex');
let count=0;
const digests=[['sha256','e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855','ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad','cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0'],['sha3-256','a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a','3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532','5c8875ae474a3634ba4fd55ec85bffd661f32aca75c6d699d0cdcb6c115891c1']];
for(const [alg,...want] of digests)for(const [i,msg] of [Buffer.alloc(0),Buffer.from('abc'),Buffer.alloc(1000000,97)].entries()){
 assert.equal(C.createHash(alg).update(msg).digest('hex'),want[i]);count++;
 for(const chunk of [1,63,64,135,136,4096]){let h=C.createHash(alg);for(let j=0;j<msg.length;j+=chunk)h.update(msg.subarray(j,j+chunk));assert.equal(h.digest('hex'),want[i]);count++;}
}
const plain=hex('00112233445566778899aabbccddeeff');
for(const [n,expected] of [[16,'69c4e0d86a7b0430d8cdb78070b4c55a'],[24,'dda97ca4864cdfe06eaf70a0ec0d7191'],[32,'8ea2b7ca516745bfeafc49904b496089']]){let k=Buffer.from(Array.from({length:n},(_,i)=>i));let c=C.createCipheriv(`aes-${n*8}-ecb`,k,null);c.setAutoPadding(false);let ct=Buffer.concat([c.update(plain),c.final()]);assert.equal(ct.toString('hex'),expected);count++;let d=C.createDecipheriv(`aes-${n*8}-ecb`,k,null);d.setAutoPadding(false);assert.deepEqual(Buffer.concat([d.update(ct),d.final()]),plain);count++;}
function aead(alg,k,iv,aad,msg,ct,tag){let c=C.createCipheriv(alg,k,iv,{authTagLength:16});c.setAAD(aad);let out=Buffer.concat([c.update(msg),c.final()]);assert.deepEqual(out,ct);assert.deepEqual(c.getAuthTag(),tag);count+=2;
 function open(a,t,z){let d=C.createDecipheriv(alg,k,iv,{authTagLength:16});d.setAAD(a);d.setAuthTag(t);let p=d.update(z);return Buffer.concat([p,d.final()]);}
 assert.deepEqual(open(aad,tag,ct),msg);count++;
 for(const which of [0,1,2]){let a=Buffer.from(aad),t=Buffer.from(tag),z=Buffer.from(ct);if(which===0)t[0]^=1;else if(which===1)z[0]^=1;else a=a.length?Buffer.from(a.map((v,i)=>i===0?v^1:v)):Buffer.from([1]);assert.throws(()=>open(a,t,z));count++;}}
aead('aes-128-gcm',Buffer.alloc(16),Buffer.alloc(12),Buffer.alloc(0),Buffer.alloc(16),hex('0388dace60b6a392f328c2b971b2fe78'),hex('ab6e47d42cec13bdf53a67b21257bddf'));
aead('chacha20-poly1305',Buffer.from(Array.from({length:32},(_,i)=>128+i)),hex('070000004041424344454647'),hex('50515253c0c1c2c3c4c5c6c7'),hex('4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e'),hex('d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116'),hex('1ae10b594f09e26a7e902ecbd0600691'));
console.log(JSON.stringify({checks:count,node:process.version,openssl:process.versions.openssl,scope:'public fixture conformance of library provider only'}));
