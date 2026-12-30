// What build.mjs needs to know about this project.
import { render } from './markdown.mjs'

const summary = 'A terminal interface and a small coding agent in Blood, under construction. Type into a grid and see the bytes that its renderer prototype sends.'

export default {
  name: 'hemoterm',
  description: summary,
  ground: 'ink',
  warning: ['Under construction.', 'There is no program to run yet. The grid on the front page is a prototype of the renderer, not hemoterm.'],
  status: 'under construction',
  nav: [['Grid', 'index.html#chamber'], ['Docs', 'docs/index.html'], ['Status', 'docs/status.html']],
  copy: [
    ['site/demo/out/renderer-prototype.wasm', 'demo/renderer-prototype.wasm'],
    ['spec/data/width.tsv', 'demo/width.tsv'],
  ],
  modules: ['demo/renderer-prototype.wasm'],
  // The declarations are quoted from the RFC, so the page cannot drift from it.
  values: (read) => {
    const rfc = read('docs/rfcs/RFC-0007-linear-patches-and-commit.md')
    const quote = ['pub linear struct PendingPatch', 'pub fn PendingPatch.discard', 'pub fn log_intent', '    needs { SessionLog }', 'pub fn inverse']
      .map((start) => {
        const line = rfc.split('\n').find((l) => l.startsWith(start))
        if (!line) throw new Error(`RFC-0007 no longer has "${start}"`)
        return line
      }).join('\n')
    return { patch: render('```blood\n' + quote + '\n```', { link: (h) => h, highlight: true }).html }
  },
  pages: [
    { file: 'index.html', out: 'index.html', title: 'hemoterm: only the cells that changed', className: 'landing', description: summary,
      css: ['theme.css', 'landing.css'], scripts: ['chamber.mjs'] },
  ],
  docs: [
    { title: 'Guides', pages: [
      ['site/docs/index.md', 'index'], ['site/docs/start.md', 'start'], ['site/docs/demo.md', 'demo'], ['site/docs/renderer.md', 'renderer'],
      ['site/docs/edits-and-undo.md', 'edits-and-undo'], ['site/docs/status.md', 'status'], ['CONTRIBUTING.md', 'contributing'],
    ] },
    { title: 'Specification', folder: 'docs/spec', out: 'spec' },
    { title: 'Design records', folder: 'docs/rfcs', out: 'rfcs' },
    { title: 'Reference', pages: [
      ['spec/README.md', 'lean-specification'], ['docs/spec/evidence/README.md', 'evidence'],
    ] },
  ],
}
