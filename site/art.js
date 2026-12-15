// A trefoil with a moving, twisted coordinate grid. Each longitudinal
// filament traces a path across the same surface.
const canvas = document.getElementById('knot')
const panel = canvas.parentElement
const gl = canvas.getContext('webgl2', {
  alpha: true,
  antialias: true,
  premultipliedAlpha: false,
  preserveDrawingBuffer: true,
})
function renderKnot() {
  const vs = `#version 300 es
 precision highp float;
 in vec2 st;
 out vec2 uv;
 out vec3 pos;
 out vec3 norm;
 uniform float aspect, rx, ry, rz, tick, spread, scale;
 const float tau = 6.28318530718;
 mat2 rot(float a){float c=cos(a),s=sin(a);return mat2(c,s,-s,c);}
 vec3 path(float t){
   return vec3(sin(t)+2.*sin(2.*t),cos(t)-2.*cos(2.*t),-1.19*sin(3.*t));
 }
 vec3 turn(vec3 v){
   v.yz=rot(rx)*v.yz;
   v.xz=rot(ry)*v.xz;
   v.xy=rot(rz)*v.xy;
   return v;
 }
 void main(){
   uv=st;
   float u=st.x*tau;
   vec3 p=path(u),t=normalize(path(u+.001)-path(u-.001));
   vec3 x=normalize(cross(t,vec3(0.,0.,1.)));
   vec3 y=cross(x,t);
   float a=st.y*tau+2.*u+.35*cos(3.*u+tick*.18);
   vec3 radial=x*cos(a)+y*sin(a);
   float r=(.64+.115*cos(3.*u+1.25)+.025*sin(5.*u+tick*.4))*spread;
   pos=turn(p+r*radial);
   norm=turn(radial);
   float w=1.-pos.z*.043;
   gl_Position=vec4(scale*(pos.xy+vec2(.01,.18))*vec2(1./aspect,1.),-.20*pos.z,w);
 }`
  const fs = `#version 300 es
 precision highp float;
 in vec2 uv;in vec3 pos;in vec3 norm;
 out vec4 col;
 uniform float tick, filaments;
 float line(float k,float width){
   float d=abs(fract(k+.5)-.5), aa=max(fwidth(k),.0001);
   return (1.-smoothstep(max(.0,width-aa*.45),width+aa*.55,d))*min(1.,width*2./aa+.13);
 }
 void main(){
   vec3 n=normalize(norm);
   float u=uv.x,v=uv.y, z=pos.z;
   float t=smoothstep(-1.6,1.5,z);
   float edge=pow(1.-abs(n.z),2.3);
   float light=.5+.5*dot(n,normalize(vec3(-.5,.74,.56)));
   float phase=.5+.5*cos(6.283185*(u*3.+.03*sin(tick*.15))-.92);
   float g=clamp(.38+.35*pos.y/3.-.31*pos.x/3.+.38*phase+.09*t,0.,1.);
   vec3 blue=vec3(.085,.32,.99);
   vec3 azure=vec3(.10,.78,.99);
   vec3 mint=vec3(.24,1.,.76);
   vec3 acid=vec3(.87,1.,.26);
   vec3 pigment=mix(blue,azure,smoothstep(.05,.52,g));
   pigment=mix(pigment,mint,smoothstep(.37,.82,g));
   pigment=mix(pigment,acid,smoothstep(.69,1.,g));
   float spec=pow(max(0.,dot(n,normalize(vec3(-.32,.68,.68)))),12.);
   float strand=line(v*filaments,.105);
   float fine=line(v*filaments*3.,.037);
   float ring=line(u*228.,.064);
   float contour=line(u*38.,.031);
   float energy=pow(.5+.5*cos(6.283185*(9.*u-tick*.19+floor(v*filaments+.5)*.131)),26.);
   float point=line(v*filaments,.22)*energy;
   float pulse=pow(.5+.5*cos(6.283185*(3.*u-tick*.13)),9.);
   float tone=.07+.78*strand+.24*ring+.18*fine+.25*contour+.28*edge;
   tone*=.36+.58*light+.44*t;
   tone+=.23*spec+.09*pulse+point*.59;
   vec3 rgb=vec3(.015,.041,.058)+pigment*tone;
   rgb+=vec3(.7,.98,1.)*(spec*.33+point*.34+edge*.10)*strand;
   col=vec4(rgb,1.);
 }`
  function shader(kind, src) {
    const s = gl.createShader(kind)
    gl.shaderSource(s, src)
    gl.compileShader(s)
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS))
      throw Error(gl.getShaderInfoLog(s))
    return s
  }
  const prog = gl.createProgram()
  gl.attachShader(prog, shader(gl.VERTEX_SHADER, vs))
  gl.attachShader(prog, shader(gl.FRAGMENT_SHADER, fs))
  gl.linkProgram(prog)
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS))
    throw Error(gl.getProgramInfoLog(prog))
  gl.useProgram(prog)
  const coords = [],
    ids = [],
    U = 576,
    V = 80
  for (let i = 0; i <= U; i++)
    for (let j = 0; j <= V; j++) {
      coords.push(i / U, j / V)
      const a = i * (V + 1) + j,
        b = a + V + 1
      if (i < U && j < V) ids.push(a, a + 1, b, b, a + 1, b + 1)
    }
  const b = gl.createBuffer()
  gl.bindBuffer(gl.ARRAY_BUFFER, b)
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(coords), gl.STATIC_DRAW)
  const loc = gl.getAttribLocation(prog, 'st')
  gl.enableVertexAttribArray(loc)
  gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0)
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer())
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint16Array(ids), gl.STATIC_DRAW)
  gl.clearColor(0, 0, 0, 0)
  gl.enable(gl.DEPTH_TEST)
  const uniforms = Object.fromEntries(
    ['rx', 'ry', 'rz', 'scale', 'tick', 'filaments', 'spread', 'aspect'].map(
      (k) => [k, gl.getUniformLocation(prog, k)],
    ),
  )
  const set = (n, v) => gl.uniform1f(uniforms[n], v)
  let x = -0.29,
    y = 0.24,
    z = 0.29,
    drag,
    clock = 0,
    last = 0,
    visible = true,
    paused = matchMedia('(prefers-reduced-motion:reduce)').matches,
    frame = 0
  function draw() {
    const aspect = canvas.width / canvas.height
    gl.viewport(0, 0, canvas.width, canvas.height)
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT)
    set('aspect', aspect)
    set('scale', Math.min(0.229, 0.225 * aspect))
    set('spread', 1.05)
    set('rx', x + 0.14 * Math.sin(clock * 0.21))
    set('ry', y + 0.21 * Math.sin(clock * 0.17))
    set('rz', z + 0.064 * Math.sin(clock * 0.12))
    set('tick', clock)
    set('filaments', 32)
    gl.drawElements(gl.TRIANGLES, ids.length, gl.UNSIGNED_SHORT, 0)
  }
  function resize() {
    const r = canvas.getBoundingClientRect(),
      d = Math.min(2, devicePixelRatio || 1)
    canvas.width = Math.max(1, Math.round(r.width * d))
    canvas.height = Math.max(1, Math.round(r.height * d))
    draw()
  }
  function loop(now) {
    frame = 0
    if (paused || !visible || document.hidden) return
    if (now - last >= 32) {
      clock += Math.min(0.07, (now - last) / 1000)
      last = now
      draw()
    }
    frame = requestAnimationFrame(loop)
  }
  function resume() {
    if (!frame && !paused && visible && !document.hidden)
      frame = requestAnimationFrame(loop)
  }
  const btn = document.querySelector('#play')
  function sync() {
    btn.setAttribute(
      'aria-label',
      paused ? 'Play animation' : 'Pause animation',
    )
    btn.title = btn.getAttribute('aria-label')
    btn.classList.toggle('paused', paused)
  }
  btn.onclick = () => {
    paused = !paused
    sync()
    resume()
  }
  document.querySelector('#reset').onclick = () => {
    x = -0.29
    y = 0.24
    z = 0.29
    clock = 0
    draw()
  }
  canvas.onpointerdown = (e) => {
    drag = [e.clientX, e.clientY]
    canvas.setPointerCapture(e.pointerId)
  }
  canvas.onpointermove = (e) => {
    if (!drag) return
    y += (e.clientX - drag[0]) * 0.008
    x -= (e.clientY - drag[1]) * 0.008
    drag = [e.clientX, e.clientY]
    draw()
  }
  canvas.onlostpointercapture = () => {
    drag = null
  }
  canvas.onkeydown = (e) => {
    if (!['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key))
      return
    e.preventDefault()
    y += e.key === 'ArrowRight' ? 0.12 : e.key === 'ArrowLeft' ? -0.12 : 0
    x += e.key === 'ArrowUp' ? 0.12 : e.key === 'ArrowDown' ? -0.12 : 0
    draw()
  }
  document.addEventListener('visibilitychange', resume)
  new ResizeObserver(resize).observe(canvas)
  new IntersectionObserver(([entry]) => {
    visible = entry.isIntersecting
    resume()
  }).observe(panel)
  resize()
  panel.classList.add('active')
  sync()
  resume()
}
if (gl)
  try {
    renderKnot()
  } catch (e) {
    console.warn('Static trefoil', e)
  }
