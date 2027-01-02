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

/-- How many names, numbers and keywords a piece of source has. -/
def wordCount (s : String) : Nat :=
  ((sourceWords s).filter fun w => (w.toList.head?.map fun c => isIdFirst c || c.isDigit).getD false).size

/-- For each name that a piece of source gives to a `have` or a `let`, in order, how many words what stands for it has: the proof or the value,
which ends where the source is no longer indented. -/
def writtenNames (lines : Array String) : Std.HashMap String (Array Nat) := Id.run do
  let mut out : Std.HashMap String (Array Nat) := {}
  for l in lines, i in [0:lines.size] do
    -- the words of a line, each with its column and the rest of the line
    let mut col := 0
    let mut before := ' '
    let mut rest := l.toList
    while !rest.isEmpty do
      let word := rest.takeWhile isIdRest
      if word.isEmpty then
        before := rest.head!
        rest := rest.tail
        col := col + 1
        continue
      let after := rest.drop word.length
      if before.isWhitespace || before == '(' then
        if ["have", "haveI", "let", "letI", "set", "suffices", "replace"].contains (String.ofList word) then
          let mut text := String.ofList after
          for m in lines.extract (i + 1) lines.size do
            let indent := (m.toList.takeWhile (· == ' ')).length
            if indent < m.length && indent ≤ col then break
            text := text ++ "\n" ++ m
          let next := (sourceWords text).getD 0 ""
          let name := if (next.toList.head?.map isIdFirst).getD false && next != "_" then next else "this"
          let value := match text.splitOn ":=" with
            | [t] => t
            | _ :: ts => ":=".intercalate ts
            | [] => ""
          out := out.insert name ((out.getD name #[]).push (wordCount value))
      before := word.getLast!
      col := col + word.length
      rest := after
  return out

end Paclib
