const assert=require('node:assert/strict');
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {chromium}=require('playwright-core');
(async()=>{
 const browser=await chromium.launch({headless:true});
 try {
   const tab=await browser.newPage({viewport:{width:1440,height:916}});
   const errors=[];
   tab.on('pageerror',e=>errors.push(String(e)));
   await tab.goto(pathToFileURL(path.resolve('../output/Kasumi-Live-compare.html')).href);
   const ready=()=>tab.evaluate(async()=>{
     await Promise.all(Array.from(document.querySelectorAll('img'),item=>item.decode()));
     return Array.from(document.querySelectorAll('img')).every(img=>img.naturalWidth===3840&&img.naturalHeight===2160);
   });
   assert(await ready());
   await tab.screenshot({path:'build/view-desktop.png'});
   for(const ref of ['control','prism']){
     await tab.click('#'+ref);
     for(let i=0;i<4;i++){
       await tab.click('#f'+i);assert(await ready());
       assert(await tab.evaluate(()=>left.src===shots[ref][shot]&&right.src===shots.live[shot]));
     }
   }
   await tab.click('#blind');assert(!(await tab.innerText('#lt')).includes('Live'));
   const key=await tab.evaluate(()=>flip);
   await tab.click('#blind');assert.equal(await tab.evaluate(()=>flip),key);
   await tab.keyboard.press('ArrowLeft');assert.equal(await tab.getAttribute('#edge','aria-valuenow'),'100');
   await tab.keyboard.press('ArrowDown');
   await tab.click('#zoom');
   const a=await tab.locator('#panel').boundingBox();
   await tab.mouse.move(a.x+120,a.y+80);await tab.mouse.down();
   await tab.mouse.move(a.x+185,a.y+110);await tab.mouse.up();
   assert.deepEqual(await tab.evaluate(()=>pan),[65,30]);
   await tab.click('#reset');
   await tab.click('#zoom');
   await tab.setViewportSize({width:390,height:840});
   await tab.click('#f2');assert(await ready());
   await tab.screenshot({path:'build/view-phone.png'});
   assert(await tab.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
   assert.deepEqual(errors,[]);console.log('PASS 12 native 4K stills, 2 pairs, labels, zoom, pan, shortcuts, desktop and phone');
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
