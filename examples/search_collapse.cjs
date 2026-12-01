// Input is a JSON array of maximal faces (arrays of positive integer vertex IDs).
// The output is a candidate only; check it in Lean before treating it as a proof.
"use strict";
const fs = require("node:fs");
function findCollapse(facets) {
  const key = face => face.join(",");
  const isSubface = (a,b) => a.every(v => b.includes(v));
  const K = new Map();
  function addFaces(facet, start, prefix) {
    if (prefix.length) K.set(key(prefix),prefix);
    for (let i=start;i<facet.length;i++) addFaces(facet,i+1,[...prefix,facet[i]]);
  }
  for (const f of facets) {
    if (!Array.isArray(f) || !f.length || f.some(v => !Number.isSafeInteger(v) || v<1) ||
        new Set(f).size!==f.length) throw Error("Expected nonempty distinct positive vertex labels");
    addFaces([...f].sort((a,b)=>a-b),0,[]);
  }
  const initialFaces = K.size;
  const moves=[];
  while (K.size>1) {
    const faces=[...K.values()].sort((a,b)=>b.length-a.length || key(a).localeCompare(key(b),"en"));
    let found;
    for (const s of faces) {
      const strict=faces.filter(t=>s.length<t.length && isSubface(s,t));
      if (strict.length===1 && strict[0].length===s.length+1) {
        found=[s,strict[0]];
        break;
      }
    }
    if (!found) break;
    moves.push(found);
    for (const f of found) K.delete(key(f));
  }
  return {initialFaces, moves, remainder:[...K.values()]};
}
if (require.main===module) {
  if (process.argv.length!==3) throw Error("Usage: node search_collapse.cjs facets.json");
  const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  if (!Array.isArray(data) || !data.length) throw Error("Expected a nonempty facet array");
  const result=findCollapse(data);
  process.stdout.write(JSON.stringify(result)+"\n");
  if (result.remainder.length!==1 || result.remainder[0].length!==1) process.exitCode=2;
}
module.exports={findCollapse};
