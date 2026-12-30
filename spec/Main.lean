import Hemoterm.Golden

open Hemoterm

def usage : String :=
  "usage: hemoterm-spec golden --out DIR\n       hemoterm-spec check --kind diff|patch|session|width"

def writeGolden (dir : String) : IO UInt32 := do
  IO.FS.createDirAll dir
  for (name, contents) in goldenFiles do
    IO.FS.writeFile (System.FilePath.mk dir / name) contents
  return 0

def runCheck (kind : String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let text ← stdin.readToEnd
  match checkText kind text with
  | .ok => return 0
  | .mismatch line detail =>
    IO.println s!"mismatch line {line}: {detail}"
    return 1
  | .invalid line detail =>
    if line = 0 then
      IO.eprintln s!"invalid input: {detail}"
    else
      IO.eprintln s!"invalid input line {line}: {detail}"
    return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["golden", "--out", dir] => writeGolden dir
  | ["check", "--kind", kind] =>
    if kind = "diff" || kind = "patch" || kind = "session" || kind = "width" then
      runCheck kind
    else
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2
