const fs=require('fs'),vm=require('vm');
const html=fs.readFileSync('/Users/tomblackburn/Developer/rh-lean/dag/viewer/index.html','utf8');
const data=html.match(/<script id="data" type="application\/json">([\s\S]*?)<\/script>/)[1];
const code=html.match(/<script>\n([\s\S]*?)<\/script>/)[1];
const els={};
function El(id){return {id,innerHTML:'',textContent:'',value:'',hidden:false,dataset:{},style:{},clientWidth:900,
 addEventListener(){},querySelector(){return {addEventListener(){},querySelectorAll(){return []}}},querySelectorAll(){return []},classList:{toggle(){},add(){}},scrollIntoView(){},scrollTop:0}}
const doc={getElementById(id){ if(id==='data')return {textContent:data}; return els[id]||(els[id]=El(id));},
 querySelectorAll(){return []},addEventListener(){}};
const store={};
const ctx={document:doc,location:{hash:''},history:{},sessionStorage:{getItem:k=>store[k]??null,setItem:(k,v)=>store[k]=v},
 window:{addEventListener(){},scrollTo(){},innerWidth:1400,scrollY:0},console,encodeURIComponent,decodeURIComponent,setTimeout,clearTimeout,JSON,Math,Set,Map};
ctx.window.location=ctx.location;
vm.createContext(ctx);
vm.runInContext(code+';this.__t={render,N,D,go}',ctx);
const {render,N,D}=ctx.__t;
function at(h){ctx.location.hash=h;render();return els.main.innerHTML;}
const live=N.find(x=>x.l&&x.d&&x.n==='RH.Stitch.riemannHypothesis_of_widen_core');
let o=at('#route=');console.log('index',o.length,/Route pages/.test(o),(o.match(/<tr/g)||[]).length);
o=at('#route='+encodeURIComponent(live.n));console.log('live',o.length,/Live route/.test(o),/widen_core/.test(o));
const other=N.find(x=>x.d&&!x.l);o=at('#route='+encodeURIComponent(other.n));console.log('other',other.n,o.length,!/Live route/.test(o));
o=at('#/areas');console.log('areas',o.length);o=at('#/areas/'+encodeURIComponent(D.areas[3]));console.log('area3',o.length);
vm.runInContext("AF=2",ctx);o=at('#/routes');console.log('routes filtered',(o.match(/class="card"/g)||[]).length);
o=at('#/live');o=at('#/ns');o=at('#/loose');o=at('#/search/zeta');o=at('#/door/'+encodeURIComponent(live.n));console.log('ok views');
