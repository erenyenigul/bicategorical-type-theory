// Unicode input for .btt files: a sequence is replaced as soon as its
// last character is typed, e.g. |> becomes ▷. Cmd+Z undoes just the
// replacement. Not inside -- comments. Off with "btt.unicodeInput": false.

const vscode = require('vscode');

const table = [
  ['\\rightsquigarrow', '⇒'],
  ['\\Rightarrow', '⇒'],
  ['\\triangleright', '▷'],
  ['\\triangleleft', '◁'],
  ['\\bullet', '•'],
  ['\\neq', '≠'],
  ['\\equiv', '≡'],
  ['\\to', '→'],
  ['\\lw', '◁'],
  ['\\rw', '▷'],
  ['\\pi', 'π'],
  ['|>', '▷'],
  ['<|', '◁'],
  ['=>', '⇒'],
  ['->', '→'],
  ['!=', '≠'],
  ['*', '•'],
];

function activate(context) {
  context.subscriptions.push(
    vscode.workspace.onDidChangeTextDocument((event) => {
      const doc = event.document;
      if (doc.languageId !== 'btt') return;
      if (event.reason !== undefined) return; // undo or redo: leave it
      if (!vscode.workspace.getConfiguration('btt').get('unicodeInput', true)) return;
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document !== doc) return;

      for (const change of event.contentChanges) {
        if (change.text.length !== 1) continue; // only single typed characters
        const end = change.range.start.translate(0, 1);
        const before = doc.lineAt(end.line).text.slice(0, end.character);
        if (before.includes('--')) continue; // a comment
        const hit = table.find(([from]) => before.endsWith(from));
        if (!hit) continue;
        const [from, to] = hit;
        const range = new vscode.Range(end.translate(0, -from.length), end);
        editor.edit((b) => b.replace(range, to), { undoStopBefore: true, undoStopAfter: false });
        return;
      }
    })
  );
}

function deactivate() {}

module.exports = { activate, deactivate };
