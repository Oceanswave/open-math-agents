import IndividualOrbitTail
import BisectionCriterion
import EffectiveExceptionalPoints
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection

def endpointNum (right:Bool) (n:ℕ):ℕ:=(path n).j+(if right then 1 else 0)
def endpointDen (n:ℕ):ℕ:=2^(16+n)
noncomputable def endpoint (right:Bool) (n:ℕ):ℝ:=(endpointNum right n:ℝ)/endpointDen n

theorem bracket_endpoints (n:ℕ):bracket n=Icc (endpoint false n) (endpoint true n):=by
  simp [bracket,Bisection.cell,endpoint,endpointNum,endpointDen]

theorem endpoints_order (n:ℕ):endpoint false n≤endpoint true n:=by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show endpointNum false n ≤ endpointNum true n by simp [endpointNum])

theorem endpoint_seed (d:Bool) (n:ℕ):endpoint d n∈Icc (5/12:ℝ) (3/7):=by
  have H:endpoint d n∈bracket n:=by
    rw [bracket_endpoints]
    cases d
    · exact ⟨le_rfl,endpoints_order n⟩
    · exact ⟨endpoints_order n,le_rfl⟩
  have h:=MinkowskiSeparation.Bisection.seed_open (seed n H)
  exact ⟨h.1.le,h.2.le⟩

theorem strictly_in_bracket {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x) {n:ℕ}
    (hx:x∈bracket n):x∈Ioo (endpoint false n) (endpoint true n):=by
  have half:=unit (seed n hx)
  have neq (d:Bool):x≠endpoint d n:=by
    intro eq
    apply Orbit.no_left_dyadic hf half fx (16+n) (endpointNum d n)
    simpa only [endpoint,endpointDen,Nat.cast_pow,Nat.cast_ofNat] using eq
  rw [bracket_endpoints] at hx
  exact ⟨lt_of_le_of_ne hx.1 (neq false).symm,lt_of_le_of_ne hx.2 (neq true)⟩

def pairEscapes (f:ℝ→ℝ) (n:ℕ):Prop:=(∃ k:ℕ,(f^[k]) (endpoint false n)<5/12) ∧
  (∃ k:ℕ,3/7<(f^[k]) (endpoint true n))

theorem unique_iff_cofinal_escape {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬twoLower f ↔ ∀ d:ℕ,∃ n≥d,pairEscapes f n:=by
  obtain ⟨l,u,H⟩:=lower_extrema_exist hf
  obtain ⟨z,fz,br⟩:=canonical_exists hf
  have zseed:=MinkowskiSeparation.Bisection.seed_open (seed 0 (br 0))
  constructor
  · intro none d
    have L:l=z:=by
      have le:=(H.bound z ⟨zseed.1.le,zseed.2.le⟩ fz).1
      exact le_antisymm le (le_of_not_gt (fun h=>none ⟨l,H.lseed,z,zseed,h,H.leftFix,fz⟩))
    have U:z=u:=by
      have le:=(H.bound z ⟨zseed.1.le,zseed.2.le⟩ fz).2
      exact le_antisymm le (le_of_not_gt (fun h=>none ⟨z,zseed,u,H.useed,h,fz,H.rightFix⟩))
    obtain ⟨a,b⟩:=strictly_in_bracket hf fz (br d)
    exact ⟨d,le_rfl,(seed_escape_sides hf H (endpoint_seed false d)).1.mp (L ▸ a),
      (seed_escape_sides hf H (endpoint_seed true d)).2.mp (U ▸ b)⟩
  · rintro cover_ ⟨a,wa,b,wb,ab,fa,fb⟩
    have trapped (x:ℝ) (wx:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (d:ℕ):x∈bracket d:=by
      obtain ⟨n,dn,left,right⟩:=cover_ d
      obtain ⟨lo,hi⟩:=H.bound x ⟨wx.1.le,wx.2.le⟩ fx
      have L:=(seed_escape_sides hf H (endpoint_seed false n)).1.mpr left
      have U:=(seed_escape_sides hf H (endpoint_seed true n)).2.mpr right
      apply (antitone_nat_of_succ_le (f:=bracket) nested) dn
      rw [bracket_endpoints]
      exact ⟨L.le.trans lo,hi.trans U.le⟩
    exact ab.ne (path_unique (trapped a wa fa) (trapped b wb fb))

def arithmeticPairEscapes (n:ℕ):Prop:=
  (∃ k:ℕ,orbitRational (endpointNum false n) (endpointDen n) k<5/12) ∧
  (∃ k:ℕ,3/7<orbitRational (endpointNum true n) (endpointDen n) k)

theorem pair_iff_arithmetic {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    pairEscapes f n ↔ arithmeticPairEscapes n:=by
  have dp:0 < endpointDen n:=by unfold endpointDen;positivity
  have bound (d:Bool):endpointNum d n≤endpointDen n:=by
    have q:=(shape n).2
    cases d <;> simp [endpointNum,endpointDen] <;> omega
  have ev (d:Bool) (k:ℕ):((orbitRational (endpointNum d n) (endpointDen n) k:ℚ):ℝ)=(f^[k+1]) (endpoint d n):=
    rational_iterate hf dp (bound d) k
  have hc:((5/12:ℚ):ℝ)=(5:ℝ)/12:=by norm_num
  have hc':((3/7:ℚ):ℝ)=(3:ℝ)/7:=by norm_num
  have rl (k:ℕ):(orbitRational (endpointNum false n) (endpointDen n) k < (5/12:ℚ)) ↔
      (f^[k+1]) (endpoint false n) < 5/12:=by rw [←ev,←hc,Rat.cast_lt]
  have rr (k:ℕ):((3/7:ℚ)<orbitRational (endpointNum true n) (endpointDen n) k) ↔
      3/7<(f^[k+1]) (endpoint true n):=by rw [←ev,←hc',Rat.cast_lt]
  constructor
  · rintro ⟨⟨k,left⟩,⟨v,right⟩⟩
    constructor
    · cases k with
      | zero=>exact ((not_lt_of_ge (endpoint_seed false n).1) left).elim
      | succ k=>exact ⟨k,(rl k).mpr left⟩
    · cases v with
      | zero=>exact ((not_lt_of_ge (endpoint_seed true n).2) right).elim
      | succ v=>exact ⟨v,(rr v).mpr right⟩
  · rintro ⟨⟨k,l⟩,⟨v,r⟩⟩;exact ⟨⟨k+1,(rl k).mp l⟩,⟨v+1,(rr v).mp r⟩⟩

theorem five_iff_cofinal_escape:(type_of% @OMA.S_oeis_a048820.main) ↔ ∀ d:ℕ,∃ n≥d,arithmeticPairEscapes n:=by
  constructor
  · intro five d
    let hf:=MinkowskiConstruction.exists_question
    have no:¬twoLower _ :=(unique_iff_signed_covers hf).mpr (five_iff_signed_covers.mp five _ hf)
    obtain ⟨n,h,e⟩:=(unique_iff_cofinal_escape hf).mp no d
    exact ⟨n,h,(pair_iff_arithmetic hf n).mp e⟩
  · intro cover_
    apply five_iff_signed_covers.mpr
    intro f hf
    apply (unique_iff_signed_covers hf).mp
    apply (unique_iff_cofinal_escape hf).mpr
    intro d
    obtain ⟨n,h,e⟩:=cover_ d
    exact ⟨n,h,(pair_iff_arithmetic hf n).mpr e⟩

#print axioms unique_iff_cofinal_escape
#print axioms pair_iff_arithmetic
#print axioms five_iff_cofinal_escape
end MinkowskiSeparation.MixedGrowth.Chords

