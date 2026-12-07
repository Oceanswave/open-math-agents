import Index1000000
namespace MinkowskiMidpoints.Batch.Cached
def natLimbs (xs : List ℕ) : ℕ := xs.foldl (fun a b=>(a <<< 8192)+b) 0
theorem checked_step {n s j : ℕ} {v w : Residual} (one : rowsR n=[v])
    (yes : safe s j v=true) (eq : (quick 18 s j).act s j v=w) : rowsR (n+s)=[w] := by
  obtain ⟨p,hi,inside_⟩:=of_decide_eq_true yes
  rw [←eq,quick_eq]
  exact fast_jump n s j v p hi one inside_

theorem reach_interval {n s j : ℕ} {v : Residual} (one : rowsR n=[v])
    (before : ∀ q,36≤q → q≤n → (rowsR q).length=1) (yes : safe s j v=true) :
    ∀ q,36≤q → q≤n+s → (rowsR q).length=1 := by
  obtain ⟨_,hi,inside_⟩:=of_decide_eq_true yes
  intro q lo end_
  by_cases early : q≤n
  · exact before q lo early
  · have h:=singleton_interval n s j v hi one inside_ (q-n) (by omega)
    simpa only [Nat.add_sub_of_le (by omega : n≤q)] using h
end MinkowskiMidpoints.Batch.Cached

