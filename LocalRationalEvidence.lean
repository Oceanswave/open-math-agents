import AttractingRationals
import LocalRationalReduction
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh.Orbit
private noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
private theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hit : f s=(4+s)/(12-5*s)) :
    pre s∈Ioo (0:ℝ) (1/2) ∧ f (pre s)=pre s ∧ 27549≤65536*pre s ∧ 65536*pre s≤27550 := by
  have den : 0<12-5*s:=by linarith [hs.2]
  have mem : pre s∈Ioo (0:ℝ) (1/2):=⟨div_pos (by linarith [hs.2]) den,(div_lt_iff₀ den).mpr (by linarith [hs.2])⟩
  have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  change f (pre s)=(13+f s)/32 at val_
  have fixed : f (pre s)=pre s:=by
    rw [val_,hit,pre]
    apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ den.ne'];ring
  have rows : (CapturedTuple.live 20).all (fun v=>decide (925*512≤v.2.2.2.2 ∧ v.2.2.2.2+1≤926*512))=true:=by decide +kernel
  obtain ⟨v,membership,lo,hi⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit 20
  obtain ⟨left,right⟩:=of_decide_eq_true (List.all_eq_true.mp rows v membership)
  have l : (925:ℝ)*512≤v.2.2.2.2:=by exact_mod_cast left
  have r : (v.2.2.2.2:ℝ)+1≤926*512:=by exact_mod_cast right
  rw [fixed] at val_
  norm_num at lo hi
  exact ⟨mem,fixed,by linarith only [l,lo,val_],by linarith only [r,hi,val_]⟩

private theorem integer_close {p q v e : ℕ} (qp : 0<q)
    (close : |(v:ℝ)/2^e-(p:ℝ)/q|<1/(q:ℝ)^2) :
    q*(v*q)<2^e+q*(p*2^e) ∧ q*(p*2^e)<2^e+q*(v*q) := by
  obtain ⟨l,r⟩:=abs_lt.mp close
  have m : 0<(2:ℝ)^e:=by positivity
  have qr : 0<(q:ℝ):=by exact_mod_cast qp
  field_simp at l r
  constructor
  · exact_mod_cast (by nlinarith only [r] : (q:ℝ)*(v*q)<2^e+q*(p*2^e))
  · exact_mod_cast (by nlinarith only [l] : (q:ℝ)*(p*2^e)<2^e+q*(v*q))

theorem arithmetic_witness : OMA.R_oeis_a048820_R1_H3_R11.H2 := by
  refine ⟨question,⟨?_,?_,?_,?_⟩,?_⟩
  · intro q;rw [question];simp
  · intro p q hp h;rw [question];simp [hp.ne',h]
  · intro p q hp h l
    dsimp only
    conv_lhs=>rw [question]
    simp only [if_neg hp.ne',if_neg (not_le.mpr h),if_pos l]
  · intro p q hp h l
    dsimp only
    conv_lhs=>rw [question]
    simp only [if_neg hp.ne',if_neg (not_le.mpr h),if_neg (not_le.mpr l)]
  · intro f hf s hs cs t ht ct lt B
    obtain ⟨as_,fs,aL,_⟩:=precell hf hs cs
    obtain ⟨at_,ft,_,bR⟩:=precell hf ht ct
    have ord : pre s<pre t:=by
      apply (div_lt_div_iff₀ (by linarith [hs.2] : 0<12-5*s) (by linarith [ht.2] : 0<12-5*t)).mpr
      nlinarith only [lt]
    obtain ⟨p,q,high,interval,close⟩:=recurrent_rational hf as_ at_ ord fs ft B
    have qp : 0<q:=by omega
    have qr : 0<(q:ℝ):=by exact_mod_cast qp
    have l : (27549:ℝ)/65536<(p:ℝ)/q:=lt_of_le_of_lt ((div_le_iff₀ (by norm_num)).mpr (by linarith only [aL])) interval.1
    have r : (p:ℝ)/q<(27550:ℝ)/65536:=lt_of_lt_of_le interval.2 ((le_div_iff₀ (by norm_num)).mpr (by linarith only [bR]))
    have ll:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<65536) qr).mp l
    have rr:=(div_lt_div_iff₀ qr (by norm_num : (0:ℝ)<65536)).mp r
    have pq : p≤q:=by exact_mod_cast (div_le_one qr).mp (by linarith [at_.2,interval.2] : (p:ℝ)/q≤1)
    rw [question_eq hf p q qp pq] at close
    refine ⟨p,q,high,?_,?_,integer_close qp close⟩
    · exact_mod_cast (by linarith only [ll] : (27549:ℝ)*q<65536*p)
    · exact_mod_cast (by linarith only [rr] : (65536:ℝ)*p<27550*q)
#print axioms arithmetic_witness
end MinkowskiSeparation.Witnesses

