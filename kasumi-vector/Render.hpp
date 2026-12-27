#pragma once
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>
#include <memory>
#include "Pressure.hpp"
#include "Solids.hpp"
#include <vector>

class Scene final {
    struct State;
    std::unique_ptr<State> state;
public:
    bool automatic=true, paused=false;
    float x=0,z=0,heat=1,yaw=.18f,pitch=.14f,zoom=1.f;
    bool cinema=false;
    double cameraStart=2.5;
    bool liveCamera=false;
    void cameraPass();
    void stopCamera();
    int quality=1;
    float exposure=1.f;
    Scene(id<MTLDevice> device, NSString *resourceFolder, int resolution,int tracer=0,Pressure mode=Pressure::Live,bool dump=false,float detail=0,bool warm=true);
    const char* raw()const;
    std::vector<PressureSample> pressureLog();
    ~Scene();
    // The editor changes a snapshot. Geometry changes become visible on
    // the next draw or advance, including draws while time is frozen.
    void setBodies(const solid::Layout& bodies);
    const solid::Layout& bodies()const;
    solid::View view(float aspect);
    int pick(float x,float y,float width,float height);
    int selected=-1;
    void reset();
    void pulse();
    void update(float dt);
    void draw(id<MTLTexture> target, id<CAMetalDrawable> drawable);
    void sync();
    double time() const;
    void advance(int ticks);
    double lastGPUTime() const;
};
