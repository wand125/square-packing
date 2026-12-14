// One construction for each odd count 2m+1, with exactly the free parameters
// in the classification when H > 1+√2. The same SVG serves as the static figure.
const r = Math.SQRT2;
export const shortSide = 2+r/3, bend = 1+r, upper = 4-r, cut = r-.5;
export const fmt = (x:number) => String(+x.toFixed(6));
export type Mode = 'pack'|'cuts'|'gap'|'sum';
type Point = [number,number];
export type Packing = {H:number,m:number,k:number,mode:Mode,offsets:Point[]};
export const initial = ():Packing => ({
  H:shortSide,m:4,k:2,mode:'pack',offsets:Array.from({length:8},()=>[0,0])
});
export const free = (p:Packing,i:number) =>
  p.H>bend && i<p.m && (i<p.k-1 || i>p.k);
export function packing(p:Packing, selected = -1) {
  const {H,m,k,mode,offsets} = p, tilted = H>bend, n = 2*m+1;
  const g = tilted ? 2+r-H : 1, W = m+g, mid = k+g/2;
  const nodes:string[] = [];
  const line = (x:number,y:number,X:number,Y:number,kind:string) =>
    nodes.push('<line class="'+kind+'" x1="'+x+'" y1="'+y+'" x2="'+X+'" y2="'+Y+'"/>');
  const text = (x:number,y:number,label:string|number,kind:string) =>
    nodes.push('<text transform="translate('+x+' '+y+') scale(.01)" class="'+kind+'">'+label+'</text>');
  const rect = (x:number,y:number,w:number,h:number,kind:string,number?:number) =>
    nodes.push('<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" class="'+kind+'"'+
      (number ? ' data-piece="'+number+'"' : '')+'/>');
  // SVG coordinates increase downwards.
  const row:{x:number,y:number,id:number}[] = [];
  function block(x:number,y:number,id:number,i:number) {
    row.push({x,y,id});
    const cls = id===n ? 'last' : i===selected ? 'selected' : id<=m ? 'bottom' : 'top';
    rect(x,y,1,1,'tile '+cls,id);
    if(mode==='pack') text(x+.5,y+.5,id,'label');
  }
  if(mode==='gap' && tilted) rect(k,0,g,H,'band');
  for(let i=0;i<m;i++){
    const x = i+(tilted && i>=k ? g : 0);
    const [a,b] = offsets[i];
    block(x,H-1-a*(H-2),i+1,i);
    block(x,b*(H-2),i+1+m,i);
  }
  if(tilted){
    const xy:Point[] = [[mid,(H-r)/2],[mid+r/2,H/2],[mid,(H+r)/2],[mid-r/2,H/2]];
    nodes.push('<polygon class="tile last" data-piece="'+n+'" points="'+xy.map(t=>t.join(',')).join(' ')+'"/>');
    if(mode==='pack') text(mid,H/2,'45°','label angle');
  } else block(m,H-1,n,m);
  rect(0,0,W,H,'outline');
  if(mode==='cuts') for(const y of [cut,H-cut]){
    line(-.055,y,W+.055,y,'guide');
    for (const q of row) if(q.y<y && y<q.y+1)
      line(q.x,y,q.x+1,y,'chord');
    const a = r/2-Math.abs(y-H/2);
    if(tilted) line(mid-a,y,mid+a,y,'chord');
  }
  if(mode==='gap' && tilted){
    for(const x of [k,k+g]){
      line(x,-.05,x,H+.05,'guide');
      for(const y of [1,H-1]) nodes.push('<circle class="contact" cx="'+x+'" cy="'+y+'" r=".043"/>');
    }
    line(k,H/2,k+g,H/2,'tick');
    text(mid,H/2-.18,'g','label');
  }
  if(mode==='sum'){
    const pieces:[number,number,string|number][] = tilted
      ? [[0,k,k],[k,g,'g'],[k+g,m-k,m-k]] : [[0,m,m],[m,1,1]];
    for(const [x,w,t] of pieces){
      rect(x,H+.1,w,.39,'part '+(t==='g'||x===m?'last':'top'));
      text(x+w/2,H+.295,t,'label');
    }
  }
  const s = Math.max(1,W/5.3), y = -.12*s, x = -.12*s;
  line(0,y,W,y,'ruler'); line(x,0,x,H,'ruler');
  for(const a of [0,W]) line(a,y*1.5,a,y*.5,'ruler');
  for(const b of [0,H]) line(x*1.5,b,x*.5,b,'ruler');
  const font = 16*s;
  nodes.push('<g font-size="'+font+'">');
  text(W/2,-.31*s,'W ≈ '+fmt(W),'size');
  nodes.push('<text class="size" transform="translate('+(-.31*s)+' '+H/2+') rotate(-90) scale(.01)">H ≈ '+fmt(H)+'</text></g>');
  const bottom = mode==='sum'?.59:.09;
  return {tilted,n,W,g,svg:nodes.join(''),viewBox:[-.49*s,-.49*s,W+.58*s,H+.49*s+bottom].join(' ')};
}
