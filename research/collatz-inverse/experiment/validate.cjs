// Test primary interactions without a network connection.
const fs=require("fs"),vm=require("vm"),assert=require("assert");
const src=fs.readFileSync(process.argv[2]||"critical-experiment.html","utf8");
const dt=src.split('type="application/json">')[1].split('</script>')[0];
const ids=Array.from(src.matchAll(/ id="([a-z]+)"/g),m=>m[1]);
const elements=Object.fromEntries(ids.map(id=>[id,{value:'',innerHTML:'',textContent:'',setAttribute(k,v){this[k]=v;},clientWidth:678,getBoundingClientRect(){return {left:0}}}]));
elements.payload.textContent=dt;
elements.design.value='U';elements.view.value='full';
const context=vm.createContext({document:{getElementById(id){assert(elements[id],id);return elements[id]}},ResizeObserver:class{observe(){}}});
vm.runInContext(src.split('<script>')[1].split('</script>')[0],context);
const payload=JSON.parse(dt);
let num=0;
for(const t of Object.keys(payload)){
 for(const k of ['H','U']) for(const v of ['full','gap','near','left']) for (const w of [228,730]){
  elements.plot.clientWidth=w;
  elements.time.value=t;elements.design.value=k;elements.view.value=v;
  elements.view.onchange();
  const out=[elements.probe.innerHTML,elements.stats.innerHTML,elements.plot.innerHTML,elements.threshold.textContent].join(' ');
  assert(!/NaN|undefined|Infinity|##/.test(out));
  assert(out.includes((payload[t][k].s[0]*100).toFixed(3)+'%'));
  assert(out.includes('<rect') && out.includes('</svg>'));
  const j=Number(elements.index.value);
  elements.next.onclick();assert.equal(+elements.index.value,j+1);
  elements.prev.onclick();assert.equal(+elements.index.value,j);
  elements.plot.onclick({clientX:100});assert(elements.index.value>=elements.index.min&&elements.index.value<=elements.index.max);
  const [min,max]=[elements.index.min,elements.index.max];
  elements.index.value=max;elements.index.oninput();assert(elements.next.disabled);assert(!/NaN|undefined/.test(elements.probe.innerHTML));
  elements.index.value=min;elements.index.oninput();assert(elements.prev.disabled);
  num++;
 }
}
console.log(num,"views and controls passed.");
