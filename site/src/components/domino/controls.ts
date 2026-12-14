import { initial, packing, free, shortSide, bend, upper, cut, fmt, type Mode } from './packing';

const byId = (id:string) => document.getElementById(id)!;
const input = (id:string) => byId(id) as HTMLInputElement;
const control = (id:string) => byId(id) as HTMLSelectElement;
const plot = byId('packing'), height = input('height'), position = input('position');
const columns = control('columns'), which = control('which');
const shift = [input('floor'),input('ceiling')];
const movement = byId('movement') as HTMLDetailsElement;
const modes = document.querySelectorAll<HTMLButtonElement>('#modes button');
const local = (en:string,ja:string) => document.documentElement.lang==='ja' ? ja : en;
const set = (id:string, en:string,ja:string) => {byId(id).textContent=local(en,ja);};
let state=initial(), selected=0;

function draw() {
  const {H,m,k,offsets,mode} = state;
  const choices:number[] = [];
  offsets.forEach((pair,i) => {if (free(state,i)) choices.push(i); else pair.fill(0);});
  if(!choices.includes(selected)) selected = choices[0] ?? -1;
  const {svg,viewBox,W,tilted,g,n} = packing(state,movement.open?selected:-1);
  plot.setAttribute('viewBox',viewBox);
  plot.innerHTML=svg;
  for(const button of modes) {
    button.setAttribute('aria-pressed',String(button.dataset.mode===mode));
    button.disabled=button.dataset.mode==='gap' && !tilted;
  }
  height.value=String(H);
  height.setAttribute('aria-valuetext',fmt(H));
  byId('height-value').textContent=fmt(H);
  columns.value=String(m);
  position.max=String(m-1);
  position.value=String(k);
  position.disabled=!tilted || m===2;
  byId('position-value').textContent=tilted?String(k):'—';
  const dimensions=tilted?'W = m + 2 + √2 − H ≈ '+fmt(W):'W = m + 1 = '+W;
  const ratio=H===shortSide && m===4?'  (2∶1)':'';
  byId('dimensions').textContent='n = '+n+'   ·   '+dimensions+ratio;
  if(mode==='cuts'){
    set('packing-title','Chords at heights '+fmt(cut)+' and '+fmt(H-cut)+'.',
      '高さ '+fmt(cut)+' と '+fmt(H-cut)+' の弦。');
    const l=fmt(g-(3-2*Math.SQRT2));
    if(tilted) set('packing-text',
      'Each cut crosses '+m+' upright squares for one unit each, and the tilted one for about '+l+'.',
      '水平線はそれぞれ、直立した '+m+' 枚を長さ 1 ずつ、斜めの 1 枚を長さ約 '+l+' だけ横切ります。');
    else set('packing-text','The bottom row uses '+(m+1)+' units and the top row uses '+m+'.',
      '下の列の弦長の合計は '+(m+1)+'、上は '+m+' です。');
  } else if(mode==='gap'){
    set('packing-title','Gap g ≈ '+fmt(g)+'.','列の間隔 g ≈ '+fmt(g)+'。');
    set('packing-text','At each of the four contacts the horizontal and vertical distances from the centre add up to √2/2.',
      '4 つの接点では、斜めの正方形の中心からの横の距離と縦の距離の和が √2/2 です。');
  } else if(mode==='sum'){
    const parts=tilted?k+' + g + '+(m-k):m+' + 1';
    byId('packing-title').textContent='W = '+parts+(tilted?' ≈ ':' = ')+fmt(W);
    if(tilted) set('packing-text','The left and right blocks leave a gap of width g. The tilted square extends into both blocks.',
      '左右の列の間隔は g。斜めの正方形は、このすき間から両側に張り出します。');
    else set('packing-text','The lower row fills the whole width.','下の列は横幅いっぱいに並びます。');
  } else if (tilted){
    set('packing-title','A 45° square between two rows of '+m+'.','上下に '+m+' 枚ずつ、中央の帯に 45° の 1 枚。');
    set('packing-text','The tilted square touches four corners. There are '+k+' columns on its left and '+(m-k)+' on its right.',
      '斜めの正方形は周囲の 4 頂点に接します。その左に '+k+' 列、右に '+(m-k)+' 列あります。');
  } else {
    set('packing-title','Two upright rows.','2 段の軸平行な配置。');
    set('packing-text','Here '+(m+1)+' squares below and '+m+' above attain the minimum width.',
      '下の列に '+(m+1)+' 枚、上の列に '+m+' 枚を置くと最小幅を達成します。');
  }
  byId('free-cols').hidden=selected<0;
  if(selected<0){
    set('free-note',tilted?'Both columns touch the tilted square.':'Choose H above 1 + √2 and m at least 3 to move a column.',
      tilted?'2 列とも斜めの駒に接し、動かせません。':'高さを 1 + √2 より大きくし、m を 3 以上にすると列を動かせます。');
    return;
  }
  if (which.dataset.key!==choices.join(',')) {
    which.replaceChildren(...choices.map(i=>new Option(String(i+1),String(i))));
    which.dataset.key=choices.join(',');
  }
  which.value=String(selected);
  const pair=offsets[selected], span=H-2;
  shift.forEach((slider,i)=>{
    const limit=Math.max(0,1-pair[1-i]);
    slider.max=String(limit);
    slider.disabled=limit===0;
    slider.value=String(pair[i]);
    slider.setAttribute('aria-valuetext',fmt(pair[i]*span));
    byId(slider.id+'-value').textContent=fmt(pair[i]*span);
  });
  const slack=fmt(Math.max(0,span*(1-pair[0]-pair[1])));
  set('free-note','The highlighted column has '+slack+' left. Each column away from the gap can move independently.',
    '強調した列の残りの余裕は '+slack+'。すき間に接しない列は独立に動かせます。');
}

function setHeight(x:number) {
  // Range inputs may round a value by a few ulps near an exact preset.
  state.H=[2,bend,shortSide,upper].find(value=>Math.abs(value-x)<1e-12) ?? x;
  if (state.H<=bend && state.mode==='gap') state.mode='pack';
  draw();
}
height.oninput=()=>setHeight(height.valueAsNumber);
byId('two').onclick=()=>setHeight(2);
byId('bend').onclick=()=>setHeight(bend);
byId('upper').onclick=()=>setHeight(upper);
columns.onchange=()=>{state.m=Number(columns.value);state.k=Math.min(state.k,state.m-1);draw();};
position.oninput=()=>{state.k=position.valueAsNumber;draw();};
for(const button of modes) button.onclick=()=>{state.mode=button.dataset.mode as Mode;draw();};
movement.ontoggle=draw;
which.onchange=()=>{selected=Number(which.value);draw();};
shift.forEach((slider,i)=>slider.oninput=()=>{
  if(selected>=0)state.offsets[selected][i]=Math.min(slider.valueAsNumber,1-state.offsets[selected][1-i]);
  draw();
});
byId('clear').onclick=()=>{for(const pair of state.offsets)pair.fill(0);draw();};
byId('restore').onclick=()=>{state=initial();selected=0;movement.open=false;draw();};
document.addEventListener('langchange',draw);
draw();
byId('modes').hidden=false;
byId('explore-controls').hidden=false;
