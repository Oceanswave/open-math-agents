import WeightedDigits
import FixedDiameter
namespace MinkowskiMidpoints.IndexRecovery
open OMA.S_oeis_a048820 Set
open MinkowskiLocalSlopes.Mesh.Blocks
def valid (n j : ℕ) (r : Residual) := decide (j < 2^n ∧
  ((r.t.natAbs.Coprime 2 ∧ (j:ℤ)*r.t ≡ r.d [ZMOD (2:ℤ)^n]) ∨
   (r.u.natAbs.Coprime 2 ∧ (j:ℤ)*r.u ≡ r.e [ZMOD (2:ℤ)^n])))

private theorem recover {n j v : ℕ} {k e z : ℤ} (jbound : j<2^n) (vbound : v<2^n)
    (cop : k.natAbs.Coprime 2) (congruent : (j:ℤ)*k ≡ e [ZMOD (2:ℤ)^n])
    (value : e=(v:ℤ)*k-2^n*z) : j=v := by
  have related : e ≡ (v:ℤ)*k [ZMOD (2:ℤ)^n] := by
    rw [value,Int.modEq_iff_dvd]
    use z;ring
  have h:=Int.ModEq.cancel_right_div_gcd (by positivity : (0:ℤ)<2^n) (congruent.trans related)
  have gcd : Int.gcd ((2:ℤ)^n) k=1 := by
    change Nat.gcd ((2:ℤ)^n).natAbs k.natAbs=1
    simpa using (cop.symm.pow_left n)
  rw [gcd] at h
  have lifted : (j:ℤ) ≡ (v:ℤ) [ZMOD (2:ℤ)^n] := by simpa using h
  change (j:ℤ) % 2^n = (v:ℤ) % 2^n at lifted
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast jbound),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast vbound)] at lifted
  exact_mod_cast lifted

theorem match_cell {n j : ℕ} {u : Cell} {r : Residual} (ub : u.j<2^n)
    (coord : coordinates n u=r) (ok : valid n j r=true) : u.j=j := by
  obtain ⟨bound,opts⟩:=of_decide_eq_true ok
  rcases opts with ⟨odd1,cong⟩|⟨odd2,cong⟩
  · apply (recover bound ub odd1 cong (z:=(4*(u.b:ℤ)+u.a)) _).symm
    rw [←coord];rfl
  · apply (recover bound ub odd2 cong (z:=(4*(u.d:ℤ)+u.c)) _).symm
    rw [←coord];rfl

theorem crossing_index {n j : ℕ} {r : Residual} (singleton : rowsR n=[r])
    (test : valid n j r=true) {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (hit : f x=MinkowskiLocalSlopes.curve x) :
    indexAt (f x) n=j ∨ indexAt (f x) n=j+1 := by
  obtain ⟨w,wm,low,high⟩:=CapturedTuple.cover hf hx hit n
  have inrange:=(MinkowskiLocalSlopes.Mesh.live_cell wm).1
  change w∈tupleLayer n at wm
  rw [←tuple_layer_eq,List.mem_map] at wm
  obtain ⟨u,um,rfl⟩:=wm
  have rm:=List.mem_map_of_mem (f:=coordinates n) um
  rw [residual_eq,singleton,List.mem_singleton] at rm
  have id:=match_cell (u:=u) inrange rm test
  change (u.j:ℝ) ≤ 2^n*f x at low
  change (2:ℝ)^n*f x ≤ u.j+1 at high
  rw [id] at low high
  have nonneg : 0≤(2:ℝ)^n*f x := (Nat.cast_nonneg j).trans low
  have a : j ≤ indexAt (f x) n := Nat.le_floor low
  have b : indexAt (f x) n ≤ j+1 := by
    exact_mod_cast (show ((indexAt (f x) n:ℕ):ℝ)≤(j:ℝ)+1 from (Nat.floor_le nonneg).trans high)
  omega
end MinkowskiMidpoints.IndexRecovery

