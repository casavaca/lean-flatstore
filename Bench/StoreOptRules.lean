import Bench.Workload
import FlatStore.StoreOpt

/-! The graph schema's `@[store_opt]` rule: two pushes on one node become `genPushEdge2`. -/

namespace Example
open FlatStore in
abbrev N := Ptr Macro.Graph.Kind.node
open FlatStore.StoreOpt

store_opt_rule genPushEdge => genPushEdge2 by genPushEdge2_eq

end Example
