import Foundation
import AppKit
import CoreGraphics

let rgb = CGColorSpace(name: CGColorSpace.sRGB)!
let out = URL(fileURLWithPath: "build/Kasumi.iconset", isDirectory: true)
try FileManager.default.createDirectory(at: out, withIntermediateDirectories: true)
func color(_ hex: Int, _ alpha: CGFloat = 1) -> CGColor {
    CGColor(colorSpace: rgb, components: [CGFloat(hex >> 16) / 255, CGFloat((hex >> 8) & 255) / 255,
                                        CGFloat(hex & 255) / 255, alpha])!
}
func gradient(_ colors: [CGColor]) -> CGGradient {
    CGGradient(colorsSpace: rgb, colors: colors as CFArray, locations: nil)!
}
func icon(_ pixels: Int, _ file: String) throws {
    let c = CGContext(data: nil, width: pixels, height: pixels, bitsPerComponent: 8, bytesPerRow: 0,
                      space: rgb, bitmapInfo: CGImageAlphaInfo.premultipliedLast.rawValue)!
    let unit = CGFloat(pixels) / 1024
    c.scaleBy(x: unit, y: unit)
    c.setLineCap(.round)
    func halo(_ x: CGFloat, _ y: CGFloat, _ w: CGFloat, _ h: CGFloat, _ hex: Int, _ alpha: CGFloat) {
        c.saveGState()
        c.translateBy(x: x, y: y)
        c.scaleBy(x: w,y: h)
        c.drawRadialGradient(gradient([color(hex, alpha), color(hex, alpha*0.27), color(hex,0)]),
                             startCenter: .zero, startRadius: 0, endCenter: .zero, endRadius: 1, options: [])
        c.restoreGState()
    }
    let panel = CGPath(roundedRect: CGRect(x: 88, y: 88, width: 848, height: 848),
                       cornerWidth: 190, cornerHeight: 190, transform: nil)
    c.saveGState()
    c.setShadow(offset: CGSize(width: 0, height: -13*unit), blur: 30*unit, color: color(0x03080e, 0.47))
    c.addPath(panel)
    c.setFillColor(color(0x07121d))
    c.fillPath()
    c.restoreGState()
    c.addPath(panel)
    c.clip()
    c.drawLinearGradient(gradient([color(0x1e4659),color(0x0a2131),color(0x030911),color(0x182331)]),
                         start: CGPoint(x: 340,y: 936), end: CGPoint(x: 645,y: 88), options: [.drawsBeforeStartLocation, .drawsAfterEndLocation])
    halo(315,850,584,610,0x459abc,0.48)
    halo(570,272,400,250,0xec6c1c,0.36)
    halo(504,281,299,122,0xff982f,0.91)
    halo(495,265,210,32,0xffec99,1)
    let base = CGRect(x: 257, y: 210, width: 510, height: 144)
    for width: CGFloat in [64, 37, 26, 17] {
        c.setLineWidth(width)
        c.setStrokeColor(width > 24 ? color(0xff6906,0.18) : (width > 20 ? color(0xff8429) : color(0xffc474)))
        c.strokeEllipse(in: base)
    }
    c.setLineWidth(6)
    c.setStrokeColor(color(0xfff5c7))
    c.strokeEllipse(in: base)
    halo(517,543,311,369,0x59cee8,0.38)
    // Three ribbons emerge from a common elliptical source.
    for band in -1...1 {
        let shift = CGFloat(band)
        func filament(_ offset: CGFloat) -> CGPath {
            let p = CGMutablePath()
            p.move(to: CGPoint(x: 502+shift*60+offset*5,y: 290))
            p.addCurve(to: CGPoint(x: 514+shift*93+offset*19,y: 528),
                       control1: CGPoint(x: 708+shift*146+offset*73,y: 397),
                       control2: CGPoint(x: 595+shift*89+offset*21,y: 462))
            p.addCurve(to: CGPoint(x: 539+shift*112+offset*9,y: 815-abs(shift)*71),
                       control1: CGPoint(x: 413+shift*87+offset*23,y: 619),
                       control2: CGPoint(x: 365+shift*118+offset*69,y: 688-abs(shift)*35))
            return p
        }
        let width: CGFloat = band == 0 ? 65 : 40
        c.addPath(filament(0))
        c.setLineWidth(width*1.65)
        c.setStrokeColor(color(0xa0efff,0.085))
        c.strokePath()
        c.saveGState()
        c.addPath(filament(0))
        c.setLineWidth(width)
        c.replacePathWithStrokedPath()
        c.clip()
        let colors = [color(0xffb842),color(0xffefe0),color(0xc2f9ff),
                      color(band == 0 ? 0xf4ffff : 0x8addec), color(0x7fdcfc,0.33)]
        c.drawLinearGradient(gradient(colors),start: CGPoint(x: 0,y: 267),end: CGPoint(x: 0,y: 850),options: [])
        c.restoreGState()
        for i in -7...7 {
            c.setStrokeColor(color(0xc2f8ff,0.11))
            c.addPath(filament(CGFloat(i)*0.15))
            c.setLineWidth(5)
            c.strokePath()
        }
    }
    halo(510,299,157,74,0xffefb6,0.94)
    c.addPath(panel)
    c.setLineWidth(14)
    c.setStrokeColor(color(0xa2daee,0.29))
    c.strokePath()
    let rep = NSBitmapImageRep(cgImage: c.makeImage()!)
    try rep.representation(using: .png, properties: [:])!.write(to: out.appendingPathComponent(file))
}
for size in [16,32,128,256,512] {
    let stem = "icon_\(size)x\(size)"
    try icon(size,stem+".png")
    try icon(size*2,stem+"@2x.png")
}
