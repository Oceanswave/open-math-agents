import EffectiveExceptionalPoints
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def precision (n:ℕ):ℚ:=1/2^n
def tubeRadius (q:ℕ):ℚ:=1/(8*(q:ℚ)^3)
def lessCertificate (p q P Q n:ℕ):Prop:=
  orbitRational p q n+precision n < orbitRational P Q n-precision n

def sameCertificate (p q P Q n a b:ℕ):Prop:=
  0 < a ∧ a < b ∧ a.Coprime b ∧
    |orbitRational p q n-(a:ℚ)/b|+precision n < tubeRadius b ∧
    |orbitRational P Q n-(a:ℚ)/b|+precision n < tubeRadius b

instance (p q P Q n:ℕ):Decidable (lessCertificate p q P Q n):=by unfold lessCertificate;infer_instance
instance (p q P Q n a b:ℕ):Decidable (sameCertificate p q P Q n a b):=by unfold sameCertificate;infer_instance

private theorem precision_small {δ:ℝ} (dp:0 < δ):∃ n:ℕ,4*(1/(2:ℝ)^n) < δ:=by
  obtain ⟨n,e⟩:=pow_unbounded_of_one_lt (4/δ) (by norm_num : (1:ℝ)<2)
  refine ⟨n,?_⟩
  rw [mul_one_div,div_lt_iff₀ (by positivity)]
  linarith only [(div_lt_iff₀ dp).mp e,mul_comm ((2:ℝ)^n) δ]

private theorem less_real (p q P Q n:ℕ):lessCertificate p q P Q n ↔
    ((orbitRational p q n:ℚ):ℝ)+1/2^n < ((orbitRational P Q n:ℚ):ℝ)-1/2^n:=by
  unfold lessCertificate precision
  have lift (a b:ℚ):a<b ↔ (a:ℝ)<(b:ℝ):=by norm_cast
  rw [lift];push_cast;rfl

private theorem tube_real (p q n a b:ℕ):
    (|orbitRational p q n-(a:ℚ)/b|+precision n < tubeRadius b) ↔
    |((orbitRational p q n:ℚ):ℝ)-(a:ℝ)/b|+1/2^n < 1/(8*(b:ℝ)^3):=by
  unfold precision tubeRadius
  have lift (a b:ℚ):a<b ↔ (a:ℝ)<(b:ℝ):=by norm_cast
  rw [lift];push_cast;rfl

theorem less_certificate_iff {p q P Q:ℕ} {x y:ℝ} (nx:Names p q x) (ny:Names P Q y):
    x < y ↔ ∃ n:ℕ,lessCertificate p q P Q n:=by
  constructor
  · intro lt
    obtain ⟨n,small⟩:=precision_small (sub_pos.mpr lt)
    refine ⟨n,(less_real ..).mpr ?_⟩
    linarith only [small,(abs_le.mp (nx n)).1,(abs_le.mp (ny n)).2]
  · rintro ⟨n,c⟩
    linarith only [(less_real ..).mp c,(abs_le.mp (nx n)).2,(abs_le.mp (ny n)).1]

theorem same_certificate_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q P Q:ℕ}
    {x y:ℝ} (xh:x∈Ioo (0:ℝ) (1/2)) (yh:y∈Ioo (0:ℝ) (1/2))
    (fx:f x=x) (fy:f y=y) (li:Liouville x) (nx:Names p q x) (ny:Names P Q y):
    x=y ↔ ∃ n a b:ℕ,sameCertificate p q P Q n a b:=by
  constructor
  · rintro rfl
    obtain ⟨a,b,ap,ab,co,_,_,near⟩:=nearby_code_of_liouville hf xh fx li
    let r:ℝ:=(a:ℝ)/b
    let R:ℝ:=1/(8*(b:ℝ)^3)
    have B:0 < (b:ℝ):=by exact_mod_cast ap.trans ab
    have close:|x-r| < R:=near.trans_le (one_div_le_one_div_of_le (by positivity) (by nlinarith only [pow_pos B 3]))
    obtain ⟨n,small⟩:=precision_small (sub_pos.mpr close)
    have one {u v:ℕ} (name:Names u v x):
        |orbitRational u v n-(a:ℚ)/b|+precision n < tubeRadius b:=by
      apply (tube_real ..).mpr
      have tri:=abs_sub_le ((orbitRational u v n:ℚ):ℝ) x r
      rw [abs_sub_comm ((orbitRational u v n:ℚ):ℝ) x] at tri
      have e:0 < (1:ℝ)/2^n:=by positivity
      change |((orbitRational u v n:ℚ):ℝ)-r|+1/2^n < R
      linarith only [small,tri,name n,e]
    exact ⟨n,a,b,ap,ab,co,one nx,one ny⟩
  · rintro ⟨n,a,b,ap,ab,co,A,C⟩
    let r:ℝ:=(a:ℝ)/b
    have one {z:ℝ} {u v:ℕ} (name:Names u v z)
        (chart:|orbitRational u v n-(a:ℚ)/b|+precision n < tubeRadius b):
        |z-r| < 1/(8*(b:ℝ)^3):=by
      have bound:=(tube_real ..).mp chart
      have tri:=abs_sub_le z ((orbitRational u v n:ℚ):ℝ) r
      change |((orbitRational u v n:ℚ):ℝ)-r|+1/2^n < _ at bound
      linarith only [bound,tri,name n]
    exact only_fixed_in_tube hf ⟨xh.1.le,by linarith [xh.2]⟩ ⟨yh.1.le,by linarith [yh.2]⟩ fx fy
      (show SharedTube 0 r x y from ⟨a,b,ap,ab,co,rfl,one nx A,one ny C⟩)

def comparisonStage (p q P Q s:ℕ):Option Ordering:=
  if ∃ n:Fin (s+1),lessCertificate p q P Q n.val then some .lt
  else if ∃ n:Fin (s+1),lessCertificate P Q p q n.val then some .gt
  else if ∃ n a b:Fin (s+1),sameCertificate p q P Q n.val a.val b.val then some .eq
  else none

theorem certified_comparison {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q P Q:ℕ}
    (wa:integerWitness p q) (wb:integerWitness P Q):
    ∃ x y:ℝ,Names p q x ∧ Names P Q y ∧ ∃ S:ℕ,∀ s≥S,
      comparisonStage p q P Q s=some (compare x y):=by
  obtain ⟨x,hx,fx,lx,nx⟩:=name_of_witness hf wa
  obtain ⟨y,hy,fy,_,ny⟩:=name_of_witness hf wb
  refine ⟨x,y,nx,ny,?_⟩
  have lt:=less_certificate_iff nx ny
  have gt:=less_certificate_iff ny nx
  have eq:=same_certificate_iff hf hx hy fx fy lx nx ny
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨n,c⟩:=lt.mp h
    refine ⟨n,fun s hs=>?_⟩
    have yes:∃ z:Fin (s+1),lessCertificate p q P Q z.val:=⟨⟨n,by omega⟩,c⟩
    simp [comparisonStage,yes,compare_lt_iff_lt.mpr h]
  · obtain ⟨n,a,b,c⟩:=eq.mp h
    refine ⟨max n (max a b),fun s hs=>?_⟩
    have yes:∃ i j k:Fin (s+1),sameCertificate p q P Q i.val j.val k.val:=⟨⟨n,by omega⟩,⟨a,by omega⟩,⟨b,by omega⟩,c⟩
    have no:¬∃ z:Fin (s+1),lessCertificate p q P Q z.val:=fun ⟨z,cz⟩=>(ne_of_lt (lt.mpr ⟨z.val,cz⟩)) h
    have no':¬∃ z:Fin (s+1),lessCertificate P Q p q z.val:=fun ⟨z,cz⟩=>(ne_of_lt (gt.mpr ⟨z.val,cz⟩)) h.symm
    simp [comparisonStage,no,no',yes,h]
  · obtain ⟨n,c⟩:=gt.mp h
    refine ⟨n,fun s hs=>?_⟩
    have yes:∃ z:Fin (s+1),lessCertificate P Q p q z.val:=⟨⟨n,by omega⟩,c⟩
    have no:¬∃ z:Fin (s+1),lessCertificate p q P Q z.val:=fun ⟨z,cz⟩=>(not_lt_of_gt h) (lt.mpr ⟨z.val,cz⟩)
    simp [comparisonStage,no,yes,compare_gt_iff_gt.mpr h]

#print axioms less_certificate_iff
#print axioms same_certificate_iff
#print axioms certified_comparison
end MinkowskiSeparation.MixedGrowth

