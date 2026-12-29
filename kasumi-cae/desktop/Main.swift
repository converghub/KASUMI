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
        self.web.load(URLRequest(url: url))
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

  func webView(
    _ webView: WKWebView, decidePolicyFor action: WKNavigationAction,
    decisionHandler: @escaping (WKNavigationActionPolicy) -> Void
  ) {
    guard let url = action.request.url, let session else {
      decisionHandler(.cancel)
      return
    }
    // Pictures, films and tables are made inside the page and saved from
    // memory. They belong to the origin of the local service.
    if url.scheme == "blob", let port = session.port,
      url.absoluteString.hasPrefix("blob:http://127.0.0.1:\(port)/")
    {
      decisionHandler(action.shouldPerformDownload ? .download : .cancel)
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
    let ending = (suggestedFilename as NSString).pathExtension
    if let smoke {
      // The check has nobody to answer a panel.
      completionHandler(smoke.appendingPathComponent("saved." + ending))
      return
    }
    let save = NSSavePanel()
    save.allowedContentTypes = [UTType(filenameExtension: ending) ?? .data]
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
  private var downloadsPending: [ObjectIdentifier: URL] = [:]
  func downloadDidFinish(_ download: WKDownload) {
    if smoke != nil {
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
    DispatchQueue.main.asyncAfter(deadline: .now() + 1.5) {
      reader.web.takeSnapshot(with: nil) { image, error in
        guard let data = image?.tiffRepresentation,
          let png = NSBitmapImageRep(data: data)?.representation(using: .png, properties: [:]),
          (try? png.write(to: folder.appendingPathComponent("papers.png"))) != nil
        else { return self.fail(error?.localizedDescription ?? "論文の画面を保存できません。") }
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

  private func captureWhenReady() {
    guard let folder = smoke else { return }
    attempts += 1
    if attempts > 180 {
      fail("標準の円柱計算を表示できません。")
      return
    }
    // Start the first example, then wait for its result.
    let ready = """
      (() => {
        if (document.body.dataset.view === 'home') {
          if (document.body.classList.contains('ready')) document.querySelector('[data-card="aero-0"]').click();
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
      self.web.takeSnapshot(with: nil) { [weak self] image, error in
        guard let self else { return }
        guard let data = image?.tiffRepresentation,
          let png = NSBitmapImageRep(data: data)?.representation(using: .png, properties: [:])
        else {
          self.fail(error?.localizedDescription ?? "画面の保存に失敗しました。")
          return
        }
        do {
          try png.write(to: folder.appendingPathComponent("result.png"))
        } catch {
          self.fail(error.localizedDescription)
          return
        }
        self.web.evaluateJavaScript("document.querySelector('#papers').click()")
        self.checkPapers(in: folder, tries: 40)
      }
    }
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
