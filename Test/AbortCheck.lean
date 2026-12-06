import Bytestore

/-!
# The out-of-memory abort really aborts

`Mem.write` is trusted to stop the process when the address is past the address limit or the value
no longer fits a word, rather than return something the logic disagrees with. That is the one
run-time behaviour of the memory primitives no differential test can reach, because a store never
gets there, so this is the test for it: the process writes past the limit and must die.

It cannot catch its own panic, so it spawns itself. Without arguments it runs both children and
checks that each aborted.

```
./.lake/build/bin/abortcheck                  # ok: both aborted as they must
./.lake/build/bin/abortcheck --child addr     # INTERNAL PANIC: out of memory, exit 1
```
-/

namespace AbortCheck
open Bytestore

/-- One word past the largest address a memory may have. -/
def pastTheLimit : Nat := 8796093022208

/-- A value that no longer fits a word. -/
def tooWide : Nat := 9223372036854775808

def child (which : String) : IO Unit := do
  let m :=
    if which == "addr" then Mem.write Mem.empty pastTheLimit 1
    else Mem.write Mem.empty 0 tooWide
  -- Never reached: the write above aborts the process.
  IO.println s!"did not abort: {m.read 0}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--child", which] => child which; return 0
  | _ =>
    let self := (← IO.appPath).toString
    let mut bad := 0
    for which in ["addr", "value"] do
      let out ← IO.Process.output { cmd := self, args := #["--child", which] }
      -- A panic leaves a non-zero exit code and says so on stderr.
      let said := (out.stderr.toLower.splitOn "out of memory").length > 1
      if out.exitCode == 0 || !said then
        IO.eprintln s!"{which}: did not abort (exit {out.exitCode}, stderr {out.stderr})"
        bad := bad + 1
    if bad == 0 then
      IO.println "ok: a write past the address limit and a value too wide both aborted"
    return if bad == 0 then 0 else 1

end AbortCheck

def main (args : List String) : IO UInt32 := AbortCheck.main args
