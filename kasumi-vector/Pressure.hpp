#pragma once
#include <cstdint>
#include <stdexcept>
#include <string>

enum class Pressure : uint32_t { Live=0, Norm=1, Vector=2, Lift=3, Dual=4, Guarded=5 };
inline Pressure parsePressure(const std::string& name) {
    if(name=="live")return Pressure::Live;
    if(name=="norm")return Pressure::Norm;
    if(name=="vector")return Pressure::Vector;
    if(name=="lift")return Pressure::Lift;
    if(name=="dual")return Pressure::Dual;
    if(name=="guarded")return Pressure::Guarded;
    throw std::invalid_argument("Use --solver live, norm, vector, lift, dual or guarded");
}
struct PressureSample {
    float relative,projected,weightNorm,rhsNorm;
    uint32_t iterations,halfSteps,rejected,passed;
    uint32_t repairs;
    float heaterX,heaterZ;
    uint32_t corrections;
    float fineProjected;
};
static_assert(sizeof(PressureSample)==52);
inline constexpr float plumeTolerance=0.00005f;
