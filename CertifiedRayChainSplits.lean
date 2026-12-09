import RationalRayChains
open private MinkowskiSeparation.LevelTest.unit_bounds from SplitChainCertificate
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def chainSplit (n i:ℕ) (c:List RayIndex):Bool:=
  let s:=mesh n i;let z:=middleQ s
  rayChain (lowerQ s) z c || rayChain z (upperQ s) c

theorem five_chains:
    chainSplit 5 13 [(6,26),(9,216),(7,54)]=true ∧
    chainSplit 9 215 [(10,430)]=true ∧ chainSplit 10 430 [(11,860)]=true ∧
    chainSplit 14 6887 [(15,13774)]=true ∧ chainSplit 16 27549 [(17,55098)]=true:=by decide +kernel

theorem chain_split_equiv {n i:ℕ} (fit:i<2^n):
    (∃c:List RayIndex,chainSplit n i c=true) ↔ ∃d:ℕ,fastSplit (mesh n i) (n+(d+1))=true:=by
  let s:=mesh n i;let z:=middleQ s;let l:=lowerQ s;let u:=upperQ s
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨A,B⟩:=MinkowskiSeparation.LevelTest.unit_bounds fit hf
  have Z:=midpoint_unit fit
  have zp:0<z:=by dsimp [z,middleQ,s,mesh];positivity
  have zo:z<1:=by
    change ((2*i+1:ℕ):ℚ)/(2*2^n:ℕ)<1
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast (show 2*i+1<2*2^n by omega)
  have lp:0<l:=(by norm_num : (0:ℚ)<5/12).trans_le (le_max_left ..)
  have uo:u<1:=(min_le_left ..).trans_lt (by norm_num : (3/7:ℚ)<1)
  have leftdom:Icc (l:ℝ) (z:ℝ)⊆Ioo (0:ℝ) 1:=fun _ h=>⟨(show (0:ℝ)<l by exact_mod_cast lp).trans_le h.1,h.2.trans_lt (by exact_mod_cast zo)⟩
  have rightdom:Icc (z:ℝ) (u:ℝ)⊆Ioo (0:ℝ) 1:=fun _ h=>⟨(show (0:ℝ)<z by exact_mod_cast zp).trans_le h.1,h.2.trans_lt (by exact_mod_cast uo)⟩
  have left: (∃c,rayChain l z c=true) ↔ ∃h,overlapsAt h l z=false:=(chain_complete hf l z leftdom).symm.trans (segment_clear_iff hf A Z)
  have right:(∃c,rayChain z u c=true) ↔ ∃h,overlapsAt h z u=false:=(chain_complete hf z u rightdom).symm.trans (segment_clear_iff hf Z B)
  have split (h:ℕ):fastSplit s h=true ↔ overlapsAt h l z=false ∨ overlapsAt h z u=false:=by
    have e:=failed_split_iff fit h
    change fastSplit s h=false ↔ overlapsAt h l z=true ∧ overlapsAt h z u=true at e
    grind
  constructor
  · rintro ⟨c,win⟩
    obtain ⟨h,W⟩:∃h,fastSplit s h=true:=by
      rcases Bool.or_eq_true_iff.mp win with yes|yes
      · obtain ⟨h,H⟩:=left.mp ⟨c,yes⟩;exact ⟨h,(split h).mpr (Or.inl H)⟩
      · obtain ⟨h,H⟩:=right.mp ⟨c,yes⟩;exact ⟨h,(split h).mpr (Or.inr H)⟩
    exact ⟨h,by simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using fast_persists fit h (n+1) W⟩
  · rintro ⟨d,win⟩
    rcases (split _).mp win with a|b
    · obtain ⟨c,ok⟩:=left.mpr ⟨_,a⟩;exact ⟨c,Bool.or_eq_true_iff.mpr (Or.inl ok)⟩
    · obtain ⟨c,ok⟩:=right.mpr ⟨_,b⟩;exact ⟨c,Bool.or_eq_true_iff.mpr (Or.inr ok)⟩

theorem five_iff_ray_chains:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n i:ℕ,splitCandidate n i → ∃c:List RayIndex,chainSplit n i c=true:=by
  rw [split_relative_criterion]
  exact forall_congr' (fun n=>forall_congr' (fun i=>forall_congr' (fun h=> (chain_split_equiv h.1).symm)))
#print axioms five_chains
#print axioms chain_split_equiv
#print axioms five_iff_ray_chains
end MinkowskiSeparation.LevelTest

