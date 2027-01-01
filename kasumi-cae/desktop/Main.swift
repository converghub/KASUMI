import AppKit
import UniformTypeIdentifiers
import WebKit

// The application stays beside the checkout. The build pins the interpreter,
// solver libraries and Metal executable under kasumi-cae/build.
@MainActor
final class Lab: NSObject, NSApplicationDelegate, WKNavigationDelegate, WKUIDelegate,
  WKDownloadDelegate
{
  private let process = Process()
  private let pipe = Pipe()
  private var window: NSWindow!
  private var web: WKWebView!
  private var session: URL?
  private var stopped = false
  private var attempts = 0
  private var observer: NSObjectProtocol?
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
    window.center()
    if smoke == nil {
      window.setFrameAutosaveName("KASUMI CAE")
      window.makeKeyAndOrderFront(nil)
      NSApp.activate(ignoringOtherApps: true)
    } else {
      window.orderBack(nil)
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
    NSApp.mainMenu = main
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

  // Verified CSV and ZIP downloads use the already checked bytes from a same-origin
  // fetch. Only allow these local blobs as downloads, never as navigations.
  private func localBlob(_ url: URL) -> Bool {
    guard let session, url.scheme == "blob" else { return false }
    let origin = session.deletingLastPathComponent().absoluteString
    return url.absoluteString.hasPrefix("blob:" + origin)
  }
  func webView(
    _ webView: WKWebView, decidePolicyFor action: WKNavigationAction,
    decisionHandler: @escaping (WKNavigationActionPolicy) -> Void
  ) {
    if let url = action.request.url, localBlob(url), action.shouldPerformDownload,
      action.sourceFrame.isMainFrame, action.sourceFrame.request.url == session
    {
      decisionHandler(.download)
      return
    }
    guard let url = action.request.url, let session,
      url.absoluteString.hasPrefix(session.absoluteString)
    else {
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
    guard let url = response.url, url == download.originalRequest?.url,
      let kind = downloadType(response, url: url, name: suggestedFilename)
    else {
      completionHandler(nil)
      let alert = NSAlert()
      alert.messageText = "保存できません。"
      alert.informativeText = "応答とファイル形式を確認できませんでした。もう一度計算してから保存してください。"
      alert.beginSheetModal(for: window)
      return
    }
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
        UUID().uuidString + (kind == .commaSeparatedText ? ".csv" : ".zip"))
      self.downloadsPending[ObjectIdentifier(download)] = tmp
      completionHandler(tmp)
    }
  }
  private func downloadType(_ response: URLResponse, url: URL, name: String) -> UTType? {
    if let http = response as? HTTPURLResponse {
      guard let session, url.absoluteString.hasPrefix(session.absoluteString),
        http.statusCode == 200, url.lastPathComponent == "bundle",
        http.mimeType == "application/zip", name.hasSuffix(".zip")
      else { return nil }
      return .zip
    }
    guard localBlob(url) else { return nil }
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
    downloads.removeValue(forKey: ObjectIdentifier(download))
    if let tmp = downloadsPending.removeValue(forKey: ObjectIdentifier(download)) {
      try? FileManager.default.removeItem(at: tmp)
    }
    NSAlert(error: error).beginSheetModal(for: window)
  }

  private func captureWhenReady() {
    guard let folder = smoke else { return }
    attempts += 1
    if attempts > 180 {
      fail("指定された計算結果を表示できません。")
      return
    }
    let coupled = CommandLine.arguments.contains("--coupled")
    let ready = coupled ? """
      !!(document.querySelector('#badge.ok') && document.querySelectorAll('#liveGrid .cgLine').length===8
          && document.querySelector('#models [data-type="coupled"].on')
          && getComputedStyle(document.querySelector('#models [data-type="coupled"].on')).backgroundColor
             !== getComputedStyle(document.querySelector('#models [data-type="aero"]')).backgroundColor
          && document.querySelector('#liveGrid')?.dataset.step === '96'
          && !document.querySelector('#phases').hidden
          && document.querySelector('#tabs [data-tab="coupled"].on')
          && document.querySelector('#notice').hidden)
      """ : """
      !!(document.querySelector('#badge.ok') && document.querySelectorAll('#summary strong').length===4
          && document.querySelector('#unit')?.textContent.includes('速さ') && document.querySelector('#notice').hidden)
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
          print("KASUMI CAE native view ready")
          NSApp.terminate(nil)
        } catch { self.fail(error.localizedDescription) }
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
