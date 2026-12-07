import CenterGrowth
open private MinkowskiLocalSlopes.Mesh.left_child MinkowskiLocalSlopes.Mesh.right_child from DyadicMesh
namespace MinkowskiLocalSlopes.Mesh

theorem live_cell {n : ℕ} {u : CapturedTuple.Cell} (mem : u∈CapturedTuple.live n) :
    u.2.2.2.2<2^n ∧ u=cell n u.2.2.2.2 := by
  induction n generalizing u with
  | zero=>
    have eq : u=(0,1,1,1,0) := List.mem_singleton.mp mem
    subst u
    exact ⟨by decide,rfl⟩
  | succ n ih=>
    obtain ⟨v,vm,ch⟩:=List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨lim,id⟩:=ih vm
    change u∈[CapturedTuple.left v,CapturedTuple.right v] at ch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ch
    rcases ch with rfl|rfl
    · change 2*v.2.2.2.2<2^(n+1) ∧ CapturedTuple.left v=cell (n+1) (2*v.2.2.2.2)
      exact ⟨by rw [pow_succ];omega,(congrArg CapturedTuple.left id).trans (MinkowskiLocalSlopes.Mesh.left_child n _)⟩
    · change 2*v.2.2.2.2+1<2^(n+1) ∧ CapturedTuple.right v=cell (n+1) (2*v.2.2.2.2+1)
      exact ⟨by rw [pow_succ];omega,(congrArg CapturedTuple.right id).trans (MinkowskiLocalSlopes.Mesh.right_child n _)⟩

def LiveGrowth : Prop := ∃ base : ℕ,∀ n>base,∀ u∈CapturedTuple.live n,
    (n+1)^8*2^n<u.2.1*u.2.2.2.1

theorem growth_steep (g : LiveGrowth) : OMA.R_oeis_a048820_R1_H3_R6.H1 := by
  apply thin_implies_steep
  apply center_implies_thin
  obtain ⟨base,h⟩:=g
  refine ⟨base,?_⟩
  intro n hn u mem
  obtain ⟨lt,eq⟩:=live_cell mem
  refine ⟨lt,?_⟩
  have w:=h n hn u mem
  have a:=congrArg (fun v : CapturedTuple.Cell=>v.2.1) eq
  have b:=congrArg (fun v : CapturedTuple.Cell=>v.2.2.2.1) eq
  change u.2.1=den n u.2.2.2.2 at a
  change u.2.2.2.1=den n (u.2.2.2.2+1) at b
  rw [←a,←b,←pow_mul]
  exact w
end MinkowskiLocalSlopes.Mesh
