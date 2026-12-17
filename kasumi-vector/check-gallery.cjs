// node check-gallery.cjs [gallery.html] [optional screenshot folder]
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const {chromium} = require('playwright-core');
const input = path.resolve(process.argv[2] || path.join(__dirname,'../output/Kasumi-Vector-compare.html'));
const snapshots = process.argv[3];
if(snapshots) fs.mkdirSync(snapshots, {recursive:true});

async function test(browser,phone) {
  const page = await browser.newPage({
    viewport:phone?{width:390,height:844}:{width:1440,height:900},
    deviceScaleFactor:phone?3:1,isMobile:phone,hasTouch:phone,offline:true
  });
  page.setDefaultTimeout(20000);
  const errors=[];
  page.on('pageerror',err=>errors.push(err.message));
  page.on('console',event=>{ if(event.type()==='error')errors.push(event.text()); });
  const snapshot = async name=>{
    if(snapshots) await page.screenshot({path:path.join(snapshots,name+'.png'),scale:'css'});
  };
  const ready=()=>page.waitForFunction(()=>document.querySelector('#stage[aria-busy=false]')&&document.querySelector('#loading').hidden);
  const interact=async id=>{
    if(phone) await page.tap('#'+id);
    else await page.click('#'+id);
    await ready();
  };
  const assertLayout = async()=>{
    const sizes=await page.evaluate(()=>{
      const items=Array.from(document.querySelectorAll('button')).filter(b=>!b.hidden);
      return {
        overflow:document.documentElement.scrollWidth>innerWidth+1,
        clipped:items.filter(b=>b.getBoundingClientRect().right>innerWidth+1||b.getBoundingClientRect().left< -1).map(b=>b.id),
        widths:items.filter(b=>b.getBoundingClientRect().width<26).map(b=>b.id)
      };
    });
    assert.deepEqual(sizes,{overflow:false,clipped:[],widths:[]});
  };
  const assertPair = async(ref,index)=>{
    assert(await page.evaluate(([ref,index])=>{
      const frame=[24,399,735,1092][index];
      const a=document.querySelector('#imageA'),b=document.querySelector('#imageB');
      return a.complete&&b.complete&&a.naturalWidth===3840&&a.naturalHeight===2160&&
             b.naturalWidth===3840&&b.naturalHeight===2160&&
             a.src===cache.get(ref+'-'+frame)&&b.src===cache.get('vector-'+frame)&&
             a.parentElement.id==='mask'&&getComputedStyle(a.parentElement).clipPath!=='none'&&
             document.querySelector('#'+ref).getAttribute('aria-pressed')==='true'&&
             document.querySelector('#frame'+index).getAttribute('aria-pressed')==='true';
    },[ref,index]));
  };
  await page.goto(pathToFileURL(input).href);
  await ready();
  await page.waitForFunction(()=>document.querySelectorAll('.thumb canvas.loaded').length===4);
  await assertPair('prism',1);
  await assertLayout();
  await snapshot(phone?'phone':'desktop');
  if(!phone){
    // No half-presented pair, including when a slower request completes late.
    await page.evaluate(()=>{
      window.badFrames=[];
      const check=()=>{
        const pair=[...document.querySelectorAll('#photo img')];
        if(pair.length!==2||pair.some(i=>!i.complete||!i.naturalWidth))window.badFrames.push(performance.now());
        if(!window.done)requestAnimationFrame(check);
      };
      check();
      for(const id of ['frame3','norm','prism','control','frame1','frame0','live'])document.getElementById(id).click();
    });
    await ready();
    await assertPair('live',0);
    for(const ref of ['prism','norm','control','live']){
      await interact(ref);
      for(let i=0;i<4;i++){await interact('frame'+i);await assertPair(ref,i);}
    }
    assert.equal(await page.evaluate(()=>cache.size),20);
    assert.deepEqual(await page.evaluate(()=>{window.done=true;return window.badFrames}),[]);
  }
  await interact('norm');await interact('frame2');
  await interact('blind');
  assert(await page.evaluate(()=>['badgeA','badgeB'].every((id,n)=>byId(id).innerText.trim()==='AB'[n])&&
        [...document.querySelectorAll('.thumb canvas')].every(c=>getComputedStyle(c).visibility==='hidden')));
  const masked = await page.evaluate(()=>[byId('imageA').src,byId('imageB').src]);
  assert(await page.evaluate(()=>[cache.get('vector-735'),cache.get('norm-735')].every(url=>
    [byId('imageA').src,byId('imageB').src].includes(url))));
  await snapshot(phone?'phone-blind':'desktop-blind');
  await interact('blind');
  assert.deepEqual(await page.evaluate(()=>[byId('imageA').src,byId('imageB').src]),masked);
  assert(await page.evaluate(()=>['A','B'].every(id=>byId('badge'+id).innerText.includes(
    byId('image'+id).src===cache.get('vector-735')?labels.vector[0]:'Norm'))));
  await interact('control');await assertPair('control',2);
  const fraction=()=>page.getAttribute('#edge','aria-valuenow');
  for(const [id,value] of [['onlyA',100],['onlyB',0],['split',50]]){
    await interact(id);
    assert.equal(await fraction(),String(value));
  }
  if(!phone){
    for(const [key,value] of [['ArrowLeft',100],['ArrowRight',0],['ArrowDown',50]]){
      await page.keyboard.press(key);assert.equal(await fraction(),String(value));
    }
    await page.keyboard.press('3');await ready();await assertPair('control',2);
  }
  const panel=await page.locator('#view').boundingBox();
  const drag=async (x,y,u,v)=>{
    const p=(a,b)=>({x:Math.round(a+panel.x),y:Math.round(b+panel.y)});
    const start=p(x,y),end=p(u,v);
    if(phone){
      const client=await page.context().newCDPSession(page);
      for(const [type,touchPoints] of [['touchStart',[start]],['touchMove',[end]],['touchEnd',[]]]){
        await client.send('Input.dispatchTouchEvent',{type,touchPoints});
      }
      await client.detach();
    }else{
      await page.mouse.move(start.x,start.y);await page.mouse.down();
      await page.mouse.move(end.x,end.y,{steps:4});await page.mouse.up();
    }
  };
  await drag(panel.width/2,panel.height/2,panel.width*.28,panel.height/2);
  await page.waitForFunction(()=>Math.abs(Number(byId('edge').getAttribute('aria-valuenow'))-28)<=1);
  await interact('zoom');await assertLayout();
  const box=()=>page.locator('#imageA').boundingBox();
  const first=await box();
  assert.equal(first.width*(phone?3:1),3840);
  assert.equal(first.height*(phone?3:1),2160);
  await drag(panel.width*.58,52,panel.width*.58+51,82);
  await page.waitForFunction(x=>document.querySelector('#imageA').getBoundingClientRect().x>x+49,first.x);
  const after=await box();
  assert(Math.abs(after.y-first.y-30)<1);
  assert.deepEqual(after,await page.locator('#imageB').boundingBox());
  await snapshot(phone?'phone-zoom':'desktop-zoom');
  await interact('center');
  assert.deepEqual(first,await box());
  await interact('zoom');await interact('split');
  await interact('full');
  await page.waitForFunction(()=>document.body.classList.contains('theater'));
  await assertLayout();
  const full=await page.locator('#stage').boundingBox();
  assert.equal(full.width,page.viewportSize().width);
  assert.equal(full.height,page.viewportSize().height);
  const framed=await page.locator('#view').boundingBox();
  assert(Math.abs(framed.width/framed.height-16/9)<.005);
  const presentation=await page.evaluate(()=>document.fullscreenElement?'native':'fit-tab');
  await snapshot(phone?'phone-full':'desktop-full');
  await interact('full');
  await page.waitForFunction(()=>!document.body.classList.contains('theater'));
  if(phone){
    await page.setViewportSize({width:568,height:320});
    await interact('full');
    await page.waitForFunction(()=>document.body.classList.contains('theater'));
    await interact('zoom');
    await assertLayout();
    await snapshot('landscape-zoom');
    await interact('zoom');
    await interact('full');
    await page.waitForFunction(()=>!document.body.classList.contains('theater'));
    await page.setViewportSize({width:390,height:844});
  }
  for(const width of (phone?[320,375,430]:[760,820,1024,1060,1200,1366,1920])){
    await page.setViewportSize({width,height:phone?800:900});await assertLayout();
  }
  assert.deepEqual(errors,[]);
  await page.close();
  console.log('PASS '+(phone?'phone touch, DPR 3':'desktop, 20 native 4K stills, keyboard, rapid switching')+
    ', blind reveal, slider, zoom, pan, fit, fullscreen ('+presentation+'), responsive layout');
}

(async()=>{
  const browser=await chromium.launch({headless:true,args:['--disable-gpu','--disable-gpu-rasterization']});
  try {await test(browser,false);await test(browser,true)}
  finally{await browser.close()}
})().catch(error=>{console.error(error);process.exitCode=1});
