#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const TITLE = "Nightly parity failed";

function gh(args, input) {
  const result = spawnSync("gh", args, { encoding: "utf8", input });
  if (result.status !== 0) throw new Error(result.stderr || result.error?.message || `gh ${args[0]} failed`);
  return result.stdout;
}

export function body(reports, runUrl) {
  // A job that stops before its first command leaves no report.
  const text = reports.length > 0 ? reports.join("\n") : "A job stopped without a report. The run has its log.\n";
  return `${text}\n[Run](${runUrl})\n`;
}

/** Adds to the open issue that this workflow wrote, or opens one. Anyone can open an issue with the same title. */
export function publish(text, call = gh) {
  const open = JSON.parse(call(["issue", "list", "--state", "open", "--limit", "1000", "--json", "number,title,author"]));
  const known = open.find((issue) => issue.title === TITLE && issue.author.login === "app/github-actions");
  if (known) call(["issue", "comment", String(known.number), "--body-file", "-"], text);
  else call(["issue", "create", "--title", TITLE, "--label", "type:bug,area:parity,priority:p0", "--body-file", "-"], text);
  return known ? known.number : null;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [dir, runUrl] = process.argv.slice(2);
  const files = existsSync(dir) ? readdirSync(dir).filter((file) => file.endsWith(".md")).sort() : [];
  const known = publish(body(files.map((file) => readFileSync(join(dir, file), "utf8")), runUrl));
  console.log(known ? `added to #${known}` : "opened an issue");
}
