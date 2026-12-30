import Lean

/-! # The source files of modules -/

namespace Paclib

open Lean

/-- Find the source file of a module in this package or one of its dependencies. -/
def findSource (mod : Name) : IO (Option System.FilePath) := do
  let rel := (mod.components.map (·.toString (escape := false)) |> System.mkFilePath).addExtension "lean"
  -- C1: a working copy of a corpus file (scripts/c1) is found first, under $PACLIB_SOURCE_ROOT
  let mut roots : Array System.FilePath := #[]
  if let some r ← IO.getEnv "PACLIB_SOURCE_ROOT" then roots := roots.push r
  roots := roots.push "."
  let pkgs : System.FilePath := ".lake" / "packages"
  if ← pkgs.isDir then
    for d in ← pkgs.readDir do roots := roots.push d.path
  -- corpora fetched by the M1d scripts (scripts/m1d/fetch.sh), each a checkout at a pinned commit
  let corpora : System.FilePath := ".lake" / "corpora"
  if ← corpora.isDir then
    for d in ← corpora.readDir do roots := roots.push d.path
  for r in roots do
    if ← (r / rel).pathExists then return some (r / rel)
  return none

/-- The words and signs of a piece of source: identifiers with their dots, and every other character that is no space by itself. -/
def sourceWords (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut word := ""
  for c in s.toList do
    if isIdRest c || isIdFirst c || c == '.' then word := word.push c
    else
      unless word.isEmpty do out := out.push word
      word := ""
      unless c.isWhitespace do out := out.push c.toString
  return if word.isEmpty then out else out.push word

/-- How often each name is given to a `have` or a `let` in a piece of source. -/
def writtenNames (s : String) : Std.HashMap String Nat := Id.run do
  let ws := sourceWords s
  let mut out : Std.HashMap String Nat := {}
  for w in ws, i in [0:ws.size] do
    unless ["have", "haveI", "let", "letI", "set", "suffices", "replace"].contains w do continue
    let next := ws.getD (i + 1) ""
    let name := if (next.toList.head?.map isIdFirst).getD false && next != "_" then next else "this"
    out := out.insert name (out.getD name 0 + 1)
  return out

end Paclib
