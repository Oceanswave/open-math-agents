import TwentyThousandBandTable
namespace FourthKernel.ExceptionRuns
open Finset OMA.S_oeis_a121571

def missingWindow (n:ℕ):Prop:=∀k:ℕ,n≤k → k<n+20000 → ¬Rep k

set_option maxRecDepth 13000 in
theorem gap_bands_info:∀I∈gapStartBands,0<I.1 ∧ I.1≤I.2 ∧ I.2≤7641766 ∧
    ∀J∈gapStartBands,¬(J.1≤I.1-1 ∧ I.1-1≤J.2) ∧ ¬(J.1≤I.2+1 ∧ I.2+1≤J.2):=by decide +kernel

theorem window_table (n:ℕ):missingWindow n ↔ covered gapStartBands n:=by
  obtain ⟨nd,_,mass,prime⟩:=basis_checks
  constructor
  · intro w
    have small:n≤340250525752:=by
      by_contra! big
      exact w n le_rfl (by omega) (NoePrior.upper n big)
    have room:n≤weight basis:=mass ▸ (by omega)
    have empty:avoids basis 20000 n:=by
      intro s sub lower upper
      exact w _ lower upper ⟨s,fun q h=>prime q (sub q h),rfl⟩
    obtain ⟨I,hm,lo,hi⟩:=(band_semantics (by decide) basis nd n).mpr ⟨room,empty⟩
    rw [←finite_band_table]
    exact ⟨I,List.mem_filter.mpr ⟨hm,decide_eq_true (lo.trans small)⟩,lo,hi⟩
  · rintro ⟨I,hm,lo,hi⟩ k nk ku ⟨s,prime',eq⟩
    have bound:= (gap_bands_info I hm).2.2.1
    rw [←finite_band_table] at hm
    have empty:=((band_semantics (by decide) basis nd n).mp
      ⟨I,(List.mem_filter.mp hm).1,lo,hi⟩).2
    apply empty s _ (eq ▸ nk) (eq ▸ ku)
    intro q h
    have low:q<53:=by
      by_contra! big
      have heavy:53^4≤q^4:=Nat.pow_le_pow_left big 4
      have fit:q^4≤∑t∈s,t^4:=single_le_sum (f:=fun t:ℕ=>t^4) (fun t _=>Nat.zero_le _) h
      omega
    have table:∀q:Fin 53,q.val.Prime → q.val∈basis:=by decide +kernel
    exact table ⟨q,low⟩ (prime' q h)

def maximalLongRun (a b:ℕ):Prop:=a+19999≤b ∧ (∀k:ℕ,a≤k → k≤b → ¬Rep k) ∧
  Rep (a-1) ∧ Rep (b+1)

theorem band_is_maximal {I:Band} (hm:I∈gapStartBands):maximalLongRun I.1 (I.2+19999):=by
  obtain ⟨pos,ord,_,gaps⟩:=gap_bands_info I hm
  have inner (k:ℕ) (lk:I.1≤k) (kh:k≤I.2+19999):¬Rep k:=by
    let j:=min k I.2
    have L:I.1≤j:=le_min lk ord
    have R:j≤I.2:=min_le_right .. 
    apply (window_table j).mpr ⟨I,hm,L,R⟩ k (min_le_left ..)
    dsimp[j];omega
  refine ⟨by omega,inner,?_,?_⟩
  · by_contra h
    have win:missingWindow (I.1-1):=by
      intro k lo hi
      by_cases e:k=I.1-1
      · exact e ▸ h
      · exact inner k (by omega) (by omega)
    obtain ⟨J,mem,l,u⟩:=(window_table _).mp win
    exact (gaps J mem).1 ⟨l,u⟩
  · by_contra h
    have win:missingWindow (I.2+1):=by
      intro k lo hi
      by_cases e:k=I.2+19999+1
      · exact e ▸ h
      · exact inner k (by omega) (by omega)
    obtain ⟨J,mem,l,u⟩:=(window_table _).mp win
    exact (gaps J mem).2 ⟨l,u⟩

def longRuns:List Band:=gapStartBands.map fun I=>(I.1,I.2+19999)

theorem exact_long_runs {a b:ℕ}:maximalLongRun a b ↔ (a,b)∈longRuns:=by
  constructor
  · rintro ⟨len,miss,left,right⟩
    have window:missingWindow a:=fun k lo hi=>miss k lo (by omega)
    obtain ⟨I,mem,lo,hi⟩:=(window_table a).mp window
    obtain ⟨width,inner,lb,rb⟩:=band_is_maximal mem
    have A:a=I.1:=by
      by_contra! ne
      exact inner (a-1) (by omega) (by omega) left
    have B:b=I.2+19999:=by
      rcases lt_trichotomy b (I.2+19999) with h|h|h
      · exact False.elim (inner (b+1) (by omega) (by omega) right)
      · exact h
      · exact False.elim (miss _ (by omega) (by omega) rb)
    exact List.mem_map.mpr ⟨I,mem,by rw [A,B]⟩
  · intro mem
    obtain ⟨I,inside,eq⟩:=List.mem_map.mp mem
    cases eq
    exact band_is_maximal inside

theorem long_run_census:longRuns.length=23 ∧
    let lengths:=longRuns.map (fun I=>I.2+1-I.1)
    lengths.count 23996=2 ∧ lengths.count 37195=17 ∧ lengths.count 53031=1 ∧ lengths.count 167272=3:=by decide +kernel

#print axioms window_table
#print axioms band_is_maximal
#print axioms exact_long_runs
#print axioms long_run_census
end FourthKernel.ExceptionRuns
