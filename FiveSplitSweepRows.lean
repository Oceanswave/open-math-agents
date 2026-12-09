import ClippedRowEndpoints
import SplitRowSweep
open private MinkowskiSeparation.LevelTest.unit_bounds MinkowskiSeparation.LevelTest.code_value from SplitChainCertificate
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def fastSplit (s:Box) (h:ℕ):Bool:=
  let l:=lowerQ s;let r:=upperQ s;let z:ℚ:=((2*s.j+1:ℕ):ℚ)/(2*s.m:ℕ)
  fastSweep true h z l || fastSweep false h z r || fastSweep false h l z || fastSweep true h r z

theorem fast_split_eq {n i:ℕ} (size:i<2^n) (h:ℕ):fastSplit (mesh n i) h=splitSweep (mesh n i) h:=by
  let s:=mesh n i
  let z:ℚ:=((2*s.j+1:ℕ):ℚ)/(2*s.m:ℕ)
  have Z:z∈Icc (0:ℚ) 1:=by
    have p:0<(2*s.m:ℕ):=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have bound:2*s.j+1≤2*s.m:=by change 2*i+1≤2*2^n;omega
    exact ⟨by dsimp [z];positivity,(div_le_one (by exact_mod_cast p)).mpr (by exact_mod_cast bound)⟩
  obtain ⟨L,R⟩:=MinkowskiSeparation.LevelTest.unit_bounds size MinkowskiConstruction.exists_question
  have rep (q:ℚ) (valid:q∈Icc (0:ℚ) 1):((codeQ q).1:ℚ)/(codeQ q).2=q:=by
    obtain ⟨_,_,e⟩:=MinkowskiSeparation.LevelTest.code_value q valid
    apply (Rat.cast_inj (α:=ℝ)).mp
    push_cast;exact e
  change fastSplit s h=splitSweep s h
  unfold fastSplit splitSweep sweepCode
  dsimp only
  rw [rep (lowerQ s) L,rep (upperQ s) R,fast_sweep_eq true h z (lowerQ s) Z L,
    fast_sweep_eq false h z (upperQ s) Z R,fast_sweep_eq false h (lowerQ s) z L Z,
    fast_sweep_eq true h (upperQ s) z R Z]

theorem fast_persists {n i:ℕ} (size:i<2^n) (h d:ℕ):fastSplit (mesh n i) h=true → fastSplit (mesh n i) (h+d)=true:=by
  rw [fast_split_eq size,fast_split_eq size]
  simp only [splitSweep,Bool.or_eq_true,sweepCode]
  rintro (((a|b)|c)|e)
  · exact Or.inl (Or.inl (Or.inl (sweep_persists _ _ d _ _ a)))
  · exact Or.inl (Or.inl (Or.inr (sweep_persists _ _ d _ _ b)))
  · exact Or.inl (Or.inr (sweep_persists _ _ d _ _ c))
  · exact Or.inr (sweep_persists _ _ d _ _ e)

def firstPass (n i h:ℕ):Bool:=fastSplit (mesh n i) h && !(fastSplit (mesh n i) (h-1))
theorem first_verified:firstPass 5 13 10 && firstPass 9 215 11 && firstPass 10 430 12 &&
    firstPass 14 6887 16 && firstPass 16 27549 18=true:=by decide +kernel

theorem first_is_least {n i h:ℕ} (size:i<2^n) (ok:firstPass n i h=true):IsLeast {k|fastSplit (mesh n i) k=true} h:=by
  simp only [firstPass,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨yes,no⟩:=ok
  refine ⟨yes,?_⟩
  intro k hit
  by_contra! early
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show k≤h-1 by omega)
  have at_prev:fastSplit (mesh n i) (h-1)=true:=hd ▸ fast_persists size k d hit
  simp [at_prev] at no

theorem five_iff_fast_sweeps:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n i:ℕ,splitCandidate n i → ∃h:ℕ,fastSplit (mesh n i) h=true:=by
  rw [five_iff_sweeps]
  apply forall_congr';intro n;apply forall_congr';intro i;apply forall_congr';intro cand
  simp only [fast_split_eq cand.1]
#print axioms first_verified
#print axioms first_is_least
#print axioms five_iff_fast_sweeps
end MinkowskiSeparation.LevelTest
