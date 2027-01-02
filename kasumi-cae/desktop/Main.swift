import AppKit
import UniformTypeIdentifiers
import WebKit

// The application stays beside the checkout. The build pins the interpreter,
// solver libraries and Metal executable under kasumi-cae/build.
@MainActor
final class Lab: NSObject, NSApplicationDelegate, NSWindowDelegate, WKNavigationDelegate,
  WKUIDelegate, WKDownloadDelegate
{
  private let process = Process()
  private let pipe = Pipe()
  private var window: NSWindow!
  private var web: WKWebView!
  private var session: URL?
  private var stopped = false
  private var attempts = 0
  private var observer: NSObjectProtocol?
  private var tint: NSKeyValueObservation?
  private var reader: (window: NSWindow, web: WKWebView, tint: NSKeyValueObservation)?
  private var downloads: [ObjectIdentifier: (download: WKDownload, destination: URL)] = [:]
  private var runs: URL!
  private var smoke: URL? {
    let args = CommandLine.arguments
    if let i = args.firstIndex(of: "--smoke"), i + 1 < args.count {
      return URL(fileURLWithPath: args[i + 1], isDirectory: true)
    }
    return nil
  }

  private var coupledCheck: Bool { smoke != nil && CommandLine.arguments.contains("--coupled") }
  private var analysisCheck: Bool {
    coupledCheck || (smoke != nil && CommandLine.arguments.contains("--analysis"))
  }

  private func fail(_ message: String) {
    if smoke == nil {
      let a = NSAlert()
      a.messageText = "KASUMI CAE"
      a.informativeText = message
      a.runModal()
      NSApp.terminate(nil)
    } else {
      FileHandle.standardError.write(Data((message + "\n").utf8))
      stop()
      exit(1)
    }
  }

  func applicationDidFinishLaunching(_ notification: Notification) {
    let root = Bundle.main.bundleURL.deletingLastPathComponent().deletingLastPathComponent()
      .appendingPathComponent("kasumi-cae", isDirectory: true)
    let support = FileManager.default.urls(for: .applicationSupportDirectory, in: .userDomainMask)[
      0]
    runs = (smoke ?? support.appendingPathComponent("KASUMI CAE")).appendingPathComponent("Runs")
    makeMenu()
    let configuration = WKWebViewConfiguration()
    configuration.websiteDataStore = .nonPersistent()
    web = WKWebView(frame: .zero, configuration: configuration)
    web.navigationDelegate = self
    web.uiDelegate = self
    web.allowsBackForwardNavigationGestures = false
    let room = NSScreen.main?.visibleFrame.size ?? NSSize(width: 1400, height: 950)
    let frame = NSRect(
      x: 0, y: 0, width: min(1420, max(865, room.width - 72)),
      height: min(956, max(620, room.height - 98)))
    window = NSWindow(
      contentRect: frame, styleMask: [.titled, .resizable, .closable, .miniaturizable],
      backing: .buffered, defer: false)
    window.contentMinSize = NSSize(width: 830, height: 600)
    window.title = "KASUMI CAE"
    window.isReleasedWhenClosed = false
    window.contentView = web
    window.titlebarAppearsTransparent = true
    window.titleVisibility = .hidden
    window.backgroundColor = NSColor(white: 0.035, alpha: 1)
    // The bar follows the page between its dark and light looks.
    tint = web.observe(\.themeColor) { [weak self] view, _ in
      MainActor.assumeIsolated {
        guard let self, let color = view.themeColor?.usingColorSpace(.sRGB) else { return }
        self.window.backgroundColor = color
        self.window.appearance = NSAppearance(
          named: color.brightnessComponent > 0.5 ? .aqua : .darkAqua)
      }
    }
    window.delegate = self
    window.center()
    if smoke == nil {
      window.setFrameAutosaveName("KASUMI CAE")
      window.makeKeyAndOrderFront(nil)
      NSApp.activate(ignoringOtherApps: true)
    } else {
      // WebKit stops drawing in a covered window. Leave a two-point strip
      // at the edge of the screen in view, without taking the focus.
      window.level = .floating
      let screen = NSScreen.main?.frame ?? frame
      window.setFrameOrigin(NSPoint(x: screen.maxX - 2, y: screen.minY + 40))
      window.orderFrontRegardless()
    }
    process.executableURL = root.appendingPathComponent("build/runtime/bin/python")
    process.arguments = [
      "-B", "-E", "cae.py", "serve", "--root", runs.path,
      "--parent", String(ProcessInfo.processInfo.processIdentifier),
    ]
    process.currentDirectoryURL = root
    process.standardOutput = pipe
    process.standardInput = FileHandle.nullDevice
    process.terminationHandler = { [weak self] _ in
      DispatchQueue.main.async {
        guard let self, !self.stopped else { return }
        self.fail("計算サービスが終了しました。同じ保存先を使う別の画面を閉じ、ビルドを確認してください。")
      }
    }
    let file = pipe.fileHandleForReading
    observer = NotificationCenter.default.addObserver(
      forName: .NSFileHandleDataAvailable, object: file, queue: .main
    ) { [weak self] _ in
      let data = file.availableData
      DispatchQueue.main.async {
        guard let self, !self.stopped else { return }
        guard let text = String(data: data, encoding: .utf8),
          let url = URL(string: text.trimmingCharacters(in: .whitespacesAndNewlines)),
          url.scheme == "http", url.host == "127.0.0.1", url.port != nil
        else {
          self.fail("ローカルの計算サービスを開始できませんでした。")
          return
        }
        self.session = url
        let entry = self.analysisCheck ? url.appendingPathComponent("analysis.html") : url
        self.web.load(URLRequest(url: entry))
        if self.smoke != nil { self.captureWhenReady() }
      }
    }
    file.waitForDataInBackgroundAndNotify()
    do {
      try process.run()
    } catch {
      fail("本体とビルド先が見つかりません。リポジトリの kasumi-cae で make app を実行してください。")
      return
    }
  }
  private func makeMenu() {
    let main = NSMenu()
    let app = NSMenu()
    main.addItem(withTitle: "KASUMI CAE", action: nil, keyEquivalent: "").submenu = app
    let open = app.addItem(withTitle: "計算記録を表示", action: #selector(reveal), keyEquivalent: "o")
    open.target = self
    app.addItem(.separator())
    app.addItem(withTitle: "隠す", action: #selector(NSApplication.hide(_:)), keyEquivalent: "h")
    app.addItem(
      withTitle: "KASUMI CAE を終了", action: #selector(NSApplication.terminate(_:)),
      keyEquivalent: "q")
    let edit = NSMenu(title: "編集")
    main.addItem(withTitle: "編集", action: nil, keyEquivalent: "").submenu = edit
    for (title, selector, key) in [
      ("元に戻す", "undo:", "z"), ("カット", "cut:", "x"), ("コピー", "copy:", "c"),
      ("ペースト", "paste:", "v"), ("すべてを選択", "selectAll:", "a"),
    ] {
      edit.addItem(withTitle: title, action: Selector(selector), keyEquivalent: key)
    }
    let show = NSMenu(title: "表示")
    main.addItem(withTitle: "表示", action: nil, keyEquivalent: "").submenu = show
    for (title, selector, key) in [
      ("戻る", "goBack:", "["), ("進む", "goForward:", "]"), ("ウインドウを閉じる", "performClose:", "w"),
    ] {
      show.addItem(withTitle: title, action: Selector(selector), keyEquivalent: key)
    }
    NSApp.mainMenu = main
  }

  // The papers open in a second window, so a calculation stays on screen.
  func webView(
    _ webView: WKWebView, createWebViewWith configuration: WKWebViewConfiguration,
    for action: WKNavigationAction, windowFeatures: WKWindowFeatures
  ) -> WKWebView? {
    guard let url = action.request.url, let session,
      url.absoluteString.hasPrefix(session.absoluteString + "papers/")
    else { return nil }
    if reader == nil {
      let settings = WKWebViewConfiguration()
      settings.websiteDataStore = .nonPersistent()
      let page = WKWebView(frame: .zero, configuration: settings)
      page.navigationDelegate = self
      page.uiDelegate = self
      page.allowsBackForwardNavigationGestures = true
      page.allowsMagnification = true
      let sheet = NSWindow(
        contentRect: window.frame.insetBy(dx: 24, dy: 24),
        styleMask: [.titled, .resizable, .closable, .miniaturizable],
        backing: .buffered, defer: false)
      sheet.contentMinSize = NSSize(width: 480, height: 480)
      sheet.title = "KASUMI の論文"
      sheet.isReleasedWhenClosed = false
      sheet.titlebarAppearsTransparent = true
      sheet.titleVisibility = .hidden
      sheet.contentView = page
      let tint = page.observe(\.underPageBackgroundColor, options: [.initial, .new]) {
        [weak sheet] view, _ in
        MainActor.assumeIsolated {
          guard let color = view.underPageBackgroundColor?.usingColorSpace(.sRGB) else { return }
          sheet?.backgroundColor = color
          sheet?.appearance = NSAppearance(
            named: color.brightnessComponent > 0.5 ? .aqua : .darkAqua)
        }
      }
      reader = (sheet, page, tint)
    }
    reader?.web.load(URLRequest(url: url))
    if smoke == nil { reader?.window.makeKeyAndOrderFront(nil) }
    return nil
  }
  func windowWillClose(_ notification: Notification) {
    if notification.object as? NSWindow === window { reader?.window.close() }
  }
  @objc func reveal() { NSWorkspace.shared.open(runs) }
  func applicationShouldTerminateAfterLastWindowClosed(_ sender: NSApplication) -> Bool { true }
  func applicationWillTerminate(_ notification: Notification) { stop() }
  private func stop() {
    stopped = true
    if let observer { NotificationCenter.default.removeObserver(observer) }
    if process.isRunning {
      process.terminate()
      process.waitUntilExit()
    }
  }

  private enum Page { case studio, analysis }
  private var downloadSources: [ObjectIdentifier: Page] = [:]

  private func source(_ view: WKWebView, _ action: WKNavigationAction) -> Page? {
    guard view === web, action.sourceFrame.isMainFrame, let session,
      let url = action.sourceFrame.request.url
    else { return nil }
    // Precision record links carry a fragment such as #case=<id>.
    let page = url.absoluteString.prefix { $0 != "#" }
    let root = session.absoluteString
    if page == root || page == root + "index.html" { return .studio }
    if page == root + "analysis.html" { return .analysis }
    return nil
  }

  private func localBlob(_ url: URL) -> Bool {
    guard let session, url.scheme == "blob" else { return false }
    let origin = session.deletingLastPathComponent().absoluteString
    return url.absoluteString.hasPrefix("blob:" + origin)
  }
  func webView(
    _ webView: WKWebView, decidePolicyFor action: WKNavigationAction,
    decisionHandler: @escaping (WKNavigationActionPolicy) -> Void
  ) {
    guard let url = action.request.url, let session else {
      decisionHandler(.cancel)
      return
    }
    // A blob cannot navigate a window. Only the application's own top-level
    // pages may export one, and each page has its own supported file types.
    if localBlob(url) {
      decisionHandler(action.shouldPerformDownload && source(webView, action) != nil ? .download : .cancel)
      return
    }
    guard url.absoluteString.hasPrefix(session.absoluteString) else {
      // References in the papers lead to publishers. They open in the browser.
      if webView === reader?.web, action.navigationType == .linkActivated, url.scheme == "https" {
        NSWorkspace.shared.open(url)
      }
      decisionHandler(.cancel)
      return
    }
    decisionHandler(
      action.shouldPerformDownload || url.lastPathComponent == "bundle" ? .download : .allow)
  }
  func webView(
    _ webView: WKWebView, navigationAction: WKNavigationAction, didBecome download: WKDownload
  ) {
    downloadSources[ObjectIdentifier(download)] = source(webView, navigationAction)
    download.delegate = self
  }
  func webView(
    _ webView: WKWebView, runOpenPanelWith parameters: WKOpenPanelParameters,
    initiatedByFrame frame: WKFrameInfo, completionHandler: @escaping ([URL]?) -> Void
  ) {
    let panel = NSOpenPanel()
    panel.canChooseDirectories = false
    panel.allowsMultipleSelection = false
    panel.allowedContentTypes = ["stp", "step", "stl", "obj", "csv", "txt", "dat"].compactMap {
      UTType(filenameExtension: $0)
    }
    panel.beginSheetModal(for: window) { result in
      completionHandler(result == .OK ? panel.urls : nil)
    }
  }

  func download(
    _ download: WKDownload, decideDestinationUsing response: URLResponse,
    suggestedFilename: String, completionHandler: @escaping (URL?) -> Void
  ) {
    let page = downloadSources.removeValue(forKey: ObjectIdentifier(download))
    guard let page, let url = response.url, url == download.originalRequest?.url,
      let kind = downloadType(response, url: url, name: suggestedFilename, from: page)
    else {
      completionHandler(nil)
      if smoke != nil { return fail("保存する応答のURLまたはファイル形式が一致しません。") }
      let alert = NSAlert()
      alert.messageText = "保存できません。"
      alert.informativeText = "応答とファイル形式を確認できませんでした。もう一度計算してから保存してください。"
      alert.beginSheetModal(for: window)
      return
    }
    if let smoke {
      guard kind == .png else {
        completionHandler(nil)
        return fail("画像以外の保存要求です。")
      }
      completionHandler(smoke.appendingPathComponent("saved.png"))
      return
    }
    let ending = (suggestedFilename as NSString).pathExtension
    let save = NSSavePanel()
    save.allowedContentTypes = [kind]
    save.nameFieldStringValue = suggestedFilename
    save.beginSheetModal(for: window) { [weak self] result in
      guard let self, result == .OK, let target = save.url else {
        completionHandler(nil)
        return
      }
      // WKDownload needs a non-existing file. Replace the chosen name
      // only after a complete download and the native save confirmation.
      self.downloads[ObjectIdentifier(download)] = (download, target)
      let tmp = FileManager.default.temporaryDirectory.appendingPathComponent(
        UUID().uuidString + "." + ending)
      self.downloadsPending[ObjectIdentifier(download)] = tmp
      completionHandler(tmp)
    }
  }
  private func downloadType(
    _ response: URLResponse, url: URL, name: String, from page: Page
  ) -> UTType? {
    if !localBlob(url) {
      guard let http = response as? HTTPURLResponse else { return nil }
      guard let session, url.absoluteString.hasPrefix(session.absoluteString),
        http.statusCode == 200, url.lastPathComponent == "bundle",
        http.mimeType == "application/zip", name.hasSuffix(".zip")
      else { return nil }
      return .zip
    }
    if page == .studio {
      switch (response.mimeType, (name as NSString).pathExtension) {
      case ("image/png", "png"): return .png
      case ("text/csv", "csv"): return .commaSeparatedText
      case ("video/mp4", "mp4"): return .mpeg4Movie
      case ("video/webm", "webm"): return UTType(filenameExtension: "webm")
      default: return nil
      }
    }
    if name == "KASUMI-survey.zip", response.mimeType == "application/zip" { return .zip }
    guard response.mimeType == "text/csv",
      [
        "arc-mixed.csv", "arc-stops.csv", "arc-thermal.csv", "KASUMI-recovery.csv",
        "coupled-heat.csv", "coupled-motion.csv",
      ].contains(name)
    else { return nil }
    return .commaSeparatedText
  }
  private var downloadsPending: [ObjectIdentifier: URL] = [:]
  func downloadDidFinish(_ download: WKDownload) {
    if let smoke {
      let saved = smoke.appendingPathComponent("saved.png")
      guard let data = try? Data(contentsOf: saved), let map = NSBitmapImageRep(data: data),
        varied(map)
      else { return fail("保存した図が無地です。") }
      print("KASUMI CAE native view ready")
      NSApp.terminate(nil)
      return
    }
    let i = ObjectIdentifier(download)
    guard let target = downloads.removeValue(forKey: i)?.destination,
      let tmp = downloadsPending.removeValue(forKey: i)
    else { return }
    let fm = FileManager.default
    do {
      if fm.fileExists(atPath: target.path) {
        _ = try fm.replaceItemAt(target, withItemAt: tmp)
      } else {
        try fm.moveItem(at: tmp, to: target)
      }
      NSWorkspace.shared.activateFileViewerSelecting([target])
    } catch {
      try? fm.removeItem(at: tmp)
      NSAlert(error: error).beginSheetModal(for: window)
    }
  }
  func download(_ download: WKDownload, didFailWithError error: Error, resumeData: Data?) {
    downloadSources.removeValue(forKey: ObjectIdentifier(download))
    if smoke != nil {
      fail(error.localizedDescription)
      return
    }
    downloads.removeValue(forKey: ObjectIdentifier(download))
    if let tmp = downloadsPending.removeValue(forKey: ObjectIdentifier(download)) {
      try? FileManager.default.removeItem(at: tmp)
    }
    NSAlert(error: error).beginSheetModal(for: window)
  }

  private func checkPapers(in folder: URL, tries: Int) {
    guard tries > 0 else { return fail("論文の案内を開けません。") }
    guard let reader, reader.web.title == "KASUMI の論文", !reader.web.isLoading else {
      DispatchQueue.main.asyncAfter(deadline: .now() + 0.35) {
        self.checkPapers(in: folder, tries: tries - 1)
      }
      return
    }
    reader.window.setFrameOrigin(window.frame.origin)
    reader.window.orderFrontRegardless()
    reader.web.evaluateJavaScript(ended)
    DispatchQueue.main.asyncAfter(deadline: .now() + 1.5) {
      reader.web.takeSnapshot(with: nil) { image, error in
        // The list at the left alone does not make a page.
        guard self.keep(image, folder.appendingPathComponent("papers.png"), from: 0.4) else {
          return self.fail(error?.localizedDescription ?? "論文の画面が無地です。")
        }
        reader.window.orderOut(nil)
        // Saving a picture ends the check in downloadDidFinish.
        self.web.evaluateJavaScript("kasumi.viewer.savePicture()") { _, error in
          if let error { self.fail(error.localizedDescription) }
        }
        DispatchQueue.main.asyncAfter(deadline: .now() + 20) {
          self.fail("図を画像として保存できません。")
        }
      }
    }
  }

  // A locked screen stops the clock of a page. End its movements.
  private let ended = """
    document.head.append(Object.assign(document.createElement('style'),
      { textContent: '*,*::before,*::after{animation:none!important;transition:none!important}' }));
    """
  private func captureWhenReady() {
    guard let folder = smoke else { return }
    attempts += 1
    if attempts > 180 {
      fail("指定された計算結果を表示できません。")
      return
    }
    let ready = coupledCheck ? """
      !!(document.querySelector('#badge.ok') && document.querySelectorAll('#liveGrid .cgLine').length===8
          && document.querySelector('#models [data-type="coupled"].on')
          && getComputedStyle(document.querySelector('#models [data-type="coupled"].on')).backgroundColor
             !== getComputedStyle(document.querySelector('#models [data-type="aero"]')).backgroundColor
          && document.querySelector('#liveGrid')?.dataset.step === '96'
          && !document.querySelector('#phases').hidden
          && document.querySelector('#tabs [data-tab="coupled"].on')
          && document.querySelector('#notice').hidden)
      """ : analysisCheck ? """
      !!(document.querySelector('#badge.ok') && document.querySelectorAll('#summary strong').length===4
          && document.querySelector('#unit')?.textContent.includes('速さ') && document.querySelector('#notice').hidden)
      """ : """
      (() => {
        if (document.body.dataset.view === 'home') {
          if (!document.body.classList.contains('ready')) return false;
          const card = document.querySelector('[data-card="aero-0"]');
          if (!card) document.querySelector('#models [data-type=aero]').click();
          else if (!card.classList.contains('on')) card.click();
          else document.querySelector('#begin').click();
          return false;
        }
        return !!(document.querySelector('#badge.ok') && document.querySelectorAll('#summary strong').length===4
          && document.querySelector('#unit')?.textContent.includes('速さ') && document.querySelector('#notice').hidden
          && document.querySelector('#recent img')?.naturalWidth > 0);
      })()
      """
    web.evaluateJavaScript(ready) { [weak self] value, _ in
      guard let self else { return }
      if value as? Bool != true {
        DispatchQueue.main.asyncAfter(deadline: .now() + 0.35) { self.captureWhenReady() }
        return
      }
      if self.analysisCheck {
        self.web.takeSnapshot(with: nil) { image, error in
          guard self.keep(image, folder.appendingPathComponent("result.png")) else {
            return self.fail(error?.localizedDescription ?? "解析画面が無地です。")
          }
          print("KASUMI CAE native view ready")
          NSApp.terminate(nil)
        }
        return
      }
      // Draw the first seconds of the smoke by hand, for the same reason.
      let still = """
        (() => {
          \(ended)
          const stage = kasumi.viewer.stage, start = performance.now();
          for (let i = 0; i < 150; i++) {
            cancelAnimationFrame(stage.ticket);
            stage.loop(start + i * 33);
          }
          return stage.cinema.ok;
        })()
        """
      self.web.evaluateJavaScript(still) { value, error in
        guard value as? Bool == true else {
          return self.fail(error?.localizedDescription ?? "立体の図を描けません。")
        }
        DispatchQueue.main.asyncAfter(deadline: .now() + 0.8) {
          self.web.takeSnapshot(with: nil) { image, error in
            guard self.keep(image, folder.appendingPathComponent("result.png")) else {
              return self.fail(error?.localizedDescription ?? "結果の画面が無地です。")
            }
            self.web.evaluateJavaScript("document.querySelector('#papers').click()")
            self.checkPapers(in: folder, tries: 40)
          }
        }
      }
    }
  }
  // Save a picture and tell whether there is something to see in it, right of
  // the given part of its width.
  private func keep(_ image: NSImage?, _ url: URL, from left: Double = 0) -> Bool {
    guard let data = image?.tiffRepresentation, let map = NSBitmapImageRep(data: data),
      let png = map.representation(using: .png, properties: [:]),
      (try? png.write(to: url)) != nil
    else { return false }
    return varied(map, from: left)
  }
  private func varied(_ map: NSBitmapImageRep, from left: Double = 0) -> Bool {
    var tones = Set<Int>()
    for y in stride(from: 0, to: map.pixelsHigh, by: max(1, map.pixelsHigh / 60)) {
      for x in stride(from: Int(left * Double(map.pixelsWide)), to: map.pixelsWide, by: max(1, map.pixelsWide / 80)) {
        guard let color = map.colorAt(x: x, y: y)?.usingColorSpace(.sRGB) else { continue }
        tones.insert(Int(color.brightnessComponent * 40))
      }
    }
    return tones.count > 5
  }
}

@main
struct KasumiCAE {
  @MainActor static func main() {
    let app = NSApplication.shared
    let lab = Lab()
    app.setActivationPolicy(CommandLine.arguments.contains("--smoke") ? .accessory : .regular)
    app.delegate = lab
    withExtendedLifetime(lab) { app.run() }
  }
}
