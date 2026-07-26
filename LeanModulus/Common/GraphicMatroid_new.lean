import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The graphic matroid

The cycle (graphic) matroid of a finite multigraph: the matroid on the edge set whose
independent sets are exactly the forests. See `docs/fairest-edge-usage.md` for why this
connection matters: the paper's spanning-tree results are really matroid facts, so we route
through `Matroid.IsBase` rather than reproving them directly.
-/

open scoped Matroid

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- The `Sym2` version of `IsLink`. `IsLink_sym2 e p` means that `e` connects
the vertices in the pair `p`. -/
def IsLink_sym2 (e : E(G)) (p : Sym2 α) : Prop :=
  ∃ x y : α, G.IsLink e x y ∧ p = s(x,y)

/-- Every edge, `e ∈ E(G)` is defined by a unique unordered pair of vertices -/
theorem endpoints_unique (e : E(G)) : ∃! (p : Sym2 α), G.IsLink_sym2 e p := by
  have he := Subtype.mem e
  obtain ⟨x, y, hxy⟩ := (G.edge_mem_iff_exists_isLink e).mp he
  refine ⟨s(x,y), ⟨x, y, hxy, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨x', y', hxy', hp'⟩ := hp
  rw [hp']
  have heq := Graph.IsLink.eq_and_eq_or_eq_and_eq hxy' hxy
  exact Sym2.eq.mpr (Sym2.rel_iff.mpr heq)

/-- Given `e ∈ E(G)`, produce the unordered pair of vertices that edge connects. -/
noncomputable def endpoints (e : E(G)) : Sym2 α :=
  (endpoints_unique G e).choose

/-- `Graph.endpoints e` produces the endpoints of `e`. -/
theorem endpoints_spec (e : E(G)) : G.IsLink_sym2 e (G.endpoints e) := by
  exact (endpoints_unique G e).choose_spec.1

/-- A set of edges `F` is a forest if it has no loops, no two edges of `F`
share the same endpoints (parallel edges would form a 2-cycle), and the
underlying simple graph on `F` is acyclic. -/
def IsForest (F : Set E(G)) : Prop :=
  (∀ e ∈ F, ¬ (G.endpoints e).IsDiag) ∧
  Set.InjOn G.endpoints F ∧
  (SimpleGraph.fromEdgeSet (G.endpoints '' F)).IsAcyclic

/-- A set of edges `T` is a spanning tree if it is a forest that is connected
and spans all vertices. -/
def IsSpanningTree (T : Set E(G)) : Prop :=
  G.IsForest T ∧ (SimpleGraph.fromEdgeSet (G.endpoints '' T)).Connected


end Graph
