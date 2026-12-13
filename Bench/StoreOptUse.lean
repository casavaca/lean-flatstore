import Bench.StoreOpt

/-! A caller in an importing module sees the registered replacement. -/

namespace Example
open FlatStore Macro

@[noinline] def callerImported (s : Graph.Store) (a b c : N) : Graph.Store := two s a b c

end Example
