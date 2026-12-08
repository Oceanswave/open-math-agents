import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-! Exact primitive Gaussian charts and periodic quadratic-residue sieves exclude this interval of cofactors, using the descent of @wtho704. Credit: @Oceanswave. -/
/-! Several primitive Gaussian multipliers can have the same norm. This extends the Gaussian descent and grid test of @wtho704 to such cofactors. Credit: @Oceanswave. -/
open private OMA.R_mo_191889_R1_H3_R1.powerful_descent OMA.R_mo_191889_R1_H3_R1.signed_coordinate OMA.R_mo_191889_R1_H3_R1.multiplier_primitive OMA.R_mo_191889_R1_H3_R1.not_four OMA.R_mo_191889_R1_H3_R1.prime_residue from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulCofactorCharts
open OMA.R_mo_191889_R1_H3_R1
def options (t : ℤ × ℤ) : List (ℤ × ℤ) := [(-t.1,t.2),(t.1,-t.2),(-t.1,-t.2),(t.1,t.2)]
def Exhaust (k h : ℕ) (ts : List (ℤ × ℤ)) : Prop :=
  ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
    e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
    ts.any (fun t => decide ((e^2-f^2,2*e*f)∈options t))=true
instance (k h : ℕ) (ts : List (ℤ × ℤ)) : Decidable (Exhaust k h ts) := by unfold Exhaust;infer_instance

theorem charts (k h : ℕ) (ts : List (ℤ × ℤ)) (pos : 0<k) (hp : 0<h) (bound : (k:ℤ)<(h:ℤ)^2) (forms : Exhaust k h ts)
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ t ∈ ts, ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-t.1)*(m^3-3*m*n^2)-t.2*(3*m^2*n-n^3) ∧
      Y^2=t.2*(m^3-3*m*n^2)-t.1*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := OMA.R_mo_191889_R1_H3_R1.powerful_descent odd pos hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=(k:ℤ) := by simpa [Zsqrtd.norm,pow_two] using wn
  have boundE := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast hp) (qr ▸ bound)
  have boundF := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (u:=f) (v:=e) (h:=(h:ℤ)) (by exact_mod_cast hp) (by rw [add_comm,qr]; exact bound)
  let i : Fin (2*h+1) := ⟨(e+h).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(f+h).toNat,by omega⟩
  have ei : (i.val:ℤ)-h=e := by dsimp [i];omega
  have fj : (j.val:ℤ)-h=f := by dsimp [j];omega
  have choices := forms i j
  dsimp only at choices
  rw [ei,fj] at choices
  obtain ⟨⟨A,D⟩,mem,test⟩ := List.any_eq_true.mp (choices qr (OMA.R_mo_191889_R1_H3_R1.multiplier_primitive hc xx yy))
  refine ⟨(A,D),mem,?_⟩
  have candidates := of_decide_eq_true test
  simp only [options] at candidates
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at candidates
  rcases candidates with ⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩ <;> rw [er,fr] at xx yy
  · exact ⟨m,n,x,y,norm,by simpa using hc,xx,by linear_combination yy⟩
  · exact ⟨-m,-n,x,y,by linear_combination norm,by simpa using hc,
      by linear_combination xx,by linear_combination yy⟩
  · exact ⟨-n,-m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩
  · exact ⟨n,m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩

def Empty (B : ℕ) (A D : ℤ) : Prop :=
  ∀ {b : ℕ}, b≤B → b%2=1 → b%3≠0 → ∀ m n X Y : ℤ,
    m^2+n^2=(b:ℤ) → X.natAbs.Coprime Y.natAbs →
    X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
    Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → False

theorem empty_grid (B width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧ 2*(origin:ℤ)=48*(width:ℤ))
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    : Empty B A D := by
  intro b bound odd unit m n X Y bn xy ex ey
  obtain ⟨op,bo,omod,wide⟩ := dims
  have cs := residues odd unit bn ex ey
  have bb : (b:ℤ)<(origin:ℤ)^2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin:ℤ)<v ∧ v<(origin:ℤ)) :
      ∃ i : ℕ, i<width ∧ v=48*(i:ℤ)+v%48-origin := by
    let i := ((v+origin)/48).toNat
    have vi : (i:ℤ)=(v+origin)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast op) (bn ▸ bb))
  obtain ⟨j,hj,nj⟩ := index n (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (v:=m) (h:=(origin:ℤ)) (by exact_mod_cast op)
    (by rw [add_comm,bn];exact bb))
  exact grid m n X Y xy ex ey (m%48,n%48) cs i j hi hj mi nj

theorem exclude (k B h : ℕ) (ts : List (ℤ × ℤ)) (dims : 0<k ∧ 0<h ∧ (k:ℤ)<(h:ℤ)^2)
    (forms : Exhaust k h ts) (none : ∀ t ∈ ts, Empty B t.1 t.2)
    {b x y : ℕ} (bound : b≤B) (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2) : False := by
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev|od
    · have d := even_iff_two_dvd.mp ev
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (OMA.R_mo_191889_R1_H3_R1.not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b%3≠0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3≠0)
    exact (by decide : 3%8≠1) (OMA.R_mo_191889_R1_H3_R1.prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨t,mem,m,n,X,Y,bn,xy,ex,ey⟩ := charts k h ts dims.1 dims.2.1 dims.2.2 forms odd cop he
  exact none t mem bound (Nat.odd_iff.mp odd) unit m n X Y bn xy ex ey
end PowerfulCofactorCharts
/-! A single surviving lattice point in a modular sieve is excluded by its nonprimitive pair of square coordinates. The periodic sieve proof below adapts the earlier proof by @wtho704. -/
open private OMA.R_mo_191889_R1_H3_R1.extend_bits OMA.R_mo_191889_R1_H3_R1.sheet_bit OMA.R_mo_191889_R1_H3_R1.sparse_row_covers from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulCofactorCharts
theorem singleton_grid (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ)) (ec : ℤ×ℤ) (ei ej : ℕ)
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := (code >>> (p*i)) &&& ((1 <<< p)-1)
    let valid (g : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let (p,inv,k,v,sq,code) := g
      decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) &&
      (List.range p).all (fun z => sq.testBit (z^2%p)) &&
      (List.range p).all (fun i =>
        let row := seed code p i
        let clip := (1<<<p)-1
        let missing := (clip-row).log2
        let entry (j : ℕ) :=
          let a := res (F i (48*(j:ℤ))) p
          let b := res (G i (48*(j:ℤ))) p
          row.testBit j || !(decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b)
        if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry)
    let sheets (c : ℤ × ℤ) := gates.map (fun g =>
      let (p,inv,k,v,_,code) := g
      let wave (i : ℕ) :=
        let s := seed code p (res (48*(i:ℤ)+c.1-origin) p)
        (Nat.rec (motive:=fun _ => ℕ) s (fun h t => t ||| (t <<< (p*2^h))) k) >>> res ((c.2-origin)*inv) p
      let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r t => t ||| ((wave r &&& ((1<<<width)-1)) <<< (width*r))) p
      (p,Nat.rec (motive:=fun _ => ℕ) base (fun h t => t ||| (t <<< ((width*p)*2^h))) v))
    let plane (c : ℤ × ℤ) (lo : ℕ) := (sheets c).foldl (fun bits g =>
      bits &&& (g.2 >>> (width*(lo%g.1)))) ((1 <<< (width*height))-1)
    let mask (c : ℤ×ℤ) (block : ℕ) := if c=ec ∧ ei/height=block then 1 <<< (width*(ei%height)+ej) else 0
    0<height → ej<width →
    (¬(F (48*(ei:ℤ)+ec.1-origin) (48*(ej:ℤ)+ec.2-origin)).natAbs.Coprime
      (G (48*(ei:ℤ)+ec.1-origin) (48*(ej:ℤ)+ec.2-origin)).natAbs) → gates.all valid=true →
    (∀ c ∈ classes, (List.range (width/height+1)).all (fun t => plane c (height*t) == mask c t)=true) →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2=F m n → Y^2=G m n → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False := by
  intro F G res seed valid sheets plane mask tall ejwidth bad good empty m n X Y cop ex ey c cm i j hi hj me ne
  have reduced (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0<p) : res a p<p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0:ℤ)<p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ) ≡ a [ZMOD (p:ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  let lo := height*(i/height)
  let r := i%height
  have split : r+lo=i := Nat.mod_add_div _ _
  have rh : r<height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets c, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true := by
    intro g member
    obtain ⟨⟨p,inv,k,v,sq,code⟩,mem,rfl⟩ := List.mem_map.mp member
    have test := List.all_eq_true.mp good _ mem
    change (decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) && _ && _)=true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨pp,cover,vcover,inverse⟩,quadratic⟩,table⟩ := test
    have hp : 0<p := by omega
    let off := res ((c.2-origin)*inv) p
    let col := (j+off)%p
    have shift : (48:ℤ)*(inv:ℤ) ≡ 1 [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48*inv ≡ 1 [MOD p] from inverse.trans (Nat.mod_eq_of_lt pp).symm)
    have left : (res m p : ℤ) ≡ m [ZMOD (p:ℤ)] := congr _ hp
    have right : 48*(col:ℤ) ≡ n [ZMOD (p:ℤ)] := by
      have base : (col:ℤ) ≡ (j:ℤ)+(off:ℤ) [ZMOD (p:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have s := (congr ((c.2-origin)*inv) hp).mul_left 48
      have t := shift.mul_left (c.2-origin)
      have o : (48:ℤ)*off ≡ c.2-origin [ZMOD (p:ℤ)] := by
        calc (48:ℤ)*off ≡ 48*((c.2-origin)*inv) [ZMOD (p:ℤ)] := s
             _ = (c.2-origin)*(48*inv) := by ring
             _ ≡ (c.2-origin)*1 [ZMOD (p:ℤ)] := t
             _ = c.2-origin := by ring
      calc (48:ℤ)*col ≡ 48*((j:ℤ)+off) [ZMOD (p:ℤ)] := base.mul_left 48
           _ = 48*(j:ℤ)+48*off := by ring
           _ ≡ 48*(j:ℤ)+(c.2-origin) [ZMOD (p:ℤ)] := o.add_left _
           _ = n := by rw [ne];ring
    have u := (left.pow 3).sub (((left.mul (right.pow 2)).mul_left 3))
    have vcong := (((left.pow 2).mul right).mul_left 3).sub (right.pow 3)
    have f : F (res m p) (48*(col:ℤ)) ≡ F m n [ZMOD (p:ℤ)] := by
      dsimp only [F]; convert (u.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have g' : G (res m p) (48*(col:ℤ)) ≡ G m n [ZMOD (p:ℤ)] := by
      dsimp only [G]; convert (u.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z^2 [ZMOD (p:ℤ)]) : sq.testBit (res a p)=true := by
      have h := List.all_eq_true.mp quadratic (res Z p) (List.mem_range.mpr (small Z hp))
      have eq : (res Z p)^2%p=res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod,Nat.cast_pow,reduced a hp] using w
      simpa only [eq] using h
    rw [←ex] at f
    rw [←ey] at g'
    have nonzero : res (F (res m p) (48*(col:ℤ))) p≠0 ∨
        res (G (res m p) (48*(col:ℤ))) p≠0 := by
      by_contra! h
      have div {a Z : ℤ} (hz : res a p=0) (e : a ≡ Z^2 [ZMOD (p:ℤ)]) : p∣Z.natAbs^2 := by
        have z : a%(p:ℤ)=0 := by rw [←reduced a hp,hz];rfl
        have d : (p:ℤ) ∣ Z^2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z^2%(p:ℤ)=a%(p:ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 f) (div h.2 g')) ((cop.pow_left 2).pow_right 2)
    let pass (j : ℕ) :=
      let a := res (F (res m p) (48*(j:ℤ))) p
      let b := res (G (res m p) (48*(j:ℤ))) p
      decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b
    have actual : pass col=true := by
      simp only [pass,nonzero,decide_true,sqhit X f,sqhit Y g',Bool.true_and]
    have cell := OMA.R_mo_191889_R1_H3_R1.sparse_row_covers p (seed code p (res m p)) col pass (Nat.mod_lt _ hp) actual
      (List.all_eq_true.mp table _ (List.mem_range.mpr (small m hp)))
    let wave (t : ℕ) := (Nat.rec (motive:=fun _ => ℕ) (seed code p (res (48*(t:ℤ)+c.1-origin) p))
      (fun h w => w ||| (w <<< (p*2^h))) k) >>> off
    have index : (lo%p+r)%p=i%p := by rw [Nat.mod_add_mod, Nat.add_comm lo r,split]
    have hitrow : (wave ((lo%p+r)%p)).testBit j=true := by
      have cong : (48:ℤ)*(i%p:ℕ)+c.1-origin ≡ m [ZMOD (p:ℤ)] := by
        rw [me]
        exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).mul_left 48).add_right c.1).sub_right _
      have same : res (48*(i%p:ℕ)+c.1-origin) p=res m p := congrArg Int.toNat cong
      dsimp only [wave]
      rw [index,same,Nat.testBit_shiftRight]
      apply OMA.R_mo_191889_R1_H3_R1.extend_bits
      · have := small ((c.2-origin)*inv) hp
        dsimp only [off];omega
      · simpa only [col,Nat.add_comm] using cell
    have lim : lo%p+r < p*2^v := by have := Nat.mod_lt lo hp;omega
    have b := OMA.R_mo_191889_R1_H3_R1.sheet_bit width p v wave (lo%p+r) j lim hj hitrow
    rw [Nat.testBit_shiftRight,show width*(lo%p)+(width*r+j)=width*(lo%p+r)+j by ring]
    exact b
  have all (gs : List (ℕ × ℕ)) (v : ℕ) (hv : v.testBit (width*r+j)=true)
      (h : ∀ g ∈ gs, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true) :
      (gs.foldl (fun bits g => bits &&& (g.2 >>> (width*(lo%g.1)))) v).testBit (width*r+j)=true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      apply ih
      · simp only [Nat.testBit_and,hv,h _ List.mem_cons_self,Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have pos : width*r+j<width*height := calc
    width*r+j < width*r+width := Nat.add_lt_add_left hj _
    _ = width*(r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rh
  have alive : (plane c lo).testBit (width*r+j)=true := all _ _
    (by simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true pos) hit
  have cleared := List.all_eq_true.mp (empty c cm) (i/height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  rw [beq_iff_eq.mp cleared] at alive
  change (if c=ec ∧ ei/height=i/height then 1 <<< (width*(ei%height)+ej) else 0).testBit (width*r+j)=true at alive
  split at alive
  next witness =>
    obtain ⟨same,block⟩:=witness
    simp only [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at alive
    have col:=congrArg (fun z : ℕ => z%width) alive
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt ejwidth,Nat.mod_eq_of_lt hj] at col
    have bits : width*(ei%height)=width*r := by omega
    have rem : ei%height=r := Nat.eq_of_mul_eq_mul_left (by omega) bits
    have row : ei=i := by
      have ed:=Nat.mod_add_div ei height
      rw [block,rem] at ed
      exact ed.symm.trans split
    subst ec;subst ei;subst ej
    rw [←me,←ne,←ex,←ey,Int.natAbs_pow,Int.natAbs_pow] at bad
    exact bad ((cop.pow_left 2).pow_right 2)
  next => simp at alive
end PowerfulCofactorCharts
namespace PowerfulCofactorCharts

def hasForm (ts : List (ℤ×ℤ)) (e f : ℤ) := ts.any fun t=>decide ((e^2-f^2,2*e*f)∈options t)

def rowsCover (k h : ℕ) (ts : List (ℤ×ℤ)) : Prop :=
  ∀ i : Fin (2*h+1), let e:=(i.val:ℤ)-h; let g:=Nat.sqrt (k-e.natAbs^2)
    e.natAbs^2+g^2=k → e.natAbs.Coprime g →
    hasForm ts e g=true ∧ hasForm ts e (-g)=true

instance (k h : ℕ) (ts : List (ℤ×ℤ)) : Decidable (rowsCover k h ts) := by unfold rowsCover;infer_instance

theorem exhaust_rows {k h : ℕ} {ts : List (ℤ×ℤ)} (all : rowsCover k h ts) : Exhaust k h ts := by
  intro i j
  let e:=(i.val:ℤ)-h
  let f:=(j.val:ℤ)-h
  change e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs → hasForm ts e f=true
  intro eq co
  have cast : (e.natAbs:ℤ)^2+(f.natAbs:ℤ)^2=k:=by simpa only [Int.natCast_natAbs,sq_abs] using eq
  have nat : e.natAbs^2+f.natAbs^2=k:=by exact_mod_cast cast
  have sub : k-e.natAbs^2=f.natAbs^2:=by omega
  have rows:=all i
  
  dsimp only at rows
  change (e.natAbs^2+_ = k → e.natAbs.Coprime _ → _) at rows
  rw [sub,show Nat.sqrt (f.natAbs^2)=f.natAbs by rw [pow_two,Nat.sqrt_eq]] at rows
  obtain ⟨pos,neg⟩:=rows nat co
  rcases le_or_gt 0 f with hp|hn
  · simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using pos
  · simpa only [Int.natCast_natAbs,abs_of_neg hn,neg_neg] using neg

end PowerfulCofactorCharts
namespace PowerfulCofactorCharts

theorem residue_eight {k : ℕ} (nz : k≠0) (allowed : ∀ p∈k.primeFactors,p%8=1) : k%8=1 := by
  have prod (xs : List ℕ) (allp : ∀ p∈xs,p%8=1) : xs.prod%8=1 := by
    induction xs with
    | nil=>decide
    | cons p ps ih=>rw [List.prod_cons,Nat.mul_mod,allp p (by simp),ih (fun a h=>allp a (by simp [h]))]
  have md:=prod k.primeFactorsList (fun p h=>allowed p (List.mem_toFinset.mpr h))
  rwa [Nat.prod_primeFactorsList nz] at md

def choices (base count : ℕ) (keys : List ℕ) (ws : Array ℕ) : Prop :=
  ∀ i : Fin count,let k:=8*(base+i.val)+1;let w:=ws[i.val]!;
    k∈keys ∨ (w.Prime ∧ w∣k ∧ w%8≠1)

theorem in_choices {base count k : ℕ} {keys : List ℕ} {ws : Array ℕ}
    (table : choices base count keys ws) (nz : k≠0) (lo : base≤k/8) (hi : k/8<base+count)
    (allowed : ∀ p∈k.primeFactors,p%8=1) : k∈keys := by
  let i : Fin count:=⟨k/8-base,by omega⟩
  have md:=residue_eight nz allowed
  have eq : 8*(base+i.val)+1=k:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with member|⟨prime,dv,bad⟩
  · exact member
  · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨prime,dv,nz⟩))).elim
end PowerfulCofactorCharts
open private OMA.R_mo_191889_R1_H3_R1.exclude_fixed_cofactor
  OMA.R_mo_191889_R1_H3_R1.cubic_classes OMA.R_mo_191889_R1_H3_R1.grid_sieve
  from OMAReductions.R_mo_191889_R1_H3_R1


namespace FusedCofactor256033Form343
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 361166287 (-20735) 255192 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 361166287 792 19008 (-20735) 255192 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-20735) 255192 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,5,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,5,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-20735) 255192 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256033Form343

namespace FusedCofactor256033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 361166287) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256033^2) : False := by
  apply PowerfulCofactorCharts.exclude 256033 361166287 506 [(-20735,255192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256033Form343.verified
end FusedCofactor256033

namespace FusedCofactor256049Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 361151241 (-254001) 32320 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 361151241 792 19008 (-254001) 32320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-254001) 32320 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,5,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-254001) 32320 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256049Form32

namespace FusedCofactor256049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 361151241) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256049^2) : False := by
  apply PowerfulCofactorCharts.exclude 256049 361151241 507 [(-254001,32320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256049Form32.verified
end FusedCofactor256049

namespace FusedCofactor256057Form84
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 361143718 (-241945) 83832 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 361143718 792 19008 (-241945) 83832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-241945) 83832 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-241945) 83832 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256057Form84

namespace FusedCofactor256057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 361143718) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256057^2) : False := by
  apply PowerfulCofactorCharts.exclude 256057 361143718 507 [(-241945,83832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256057Form84.verified
end FusedCofactor256057

namespace FusedCofactor256121Form211
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 361083554 (-167079) 194120 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 361083554 792 19008 (-167079) 194120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-167079) 194120 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,5,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-167079) 194120 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256121Form211

namespace FusedCofactor256121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 361083554) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256121^2) : False := by
  apply PowerfulCofactorCharts.exclude 256121 361083554 507 [(-167079,194120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256121Form211.verified
end FusedCofactor256121

namespace FusedCofactor256129Form180
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 361076035 (-191329) 170280 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 361076035 792 19008 (-191329) 170280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-191329) 170280 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,4,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-191329) 170280 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256129Form180

namespace FusedCofactor256129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 361076035) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256129^2) : False := by
  apply PowerfulCofactorCharts.exclude 256129 361076035 507 [(-191329,170280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256129Form180.verified
end FusedCofactor256129

namespace FusedCofactor256169Form325
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 361038447 (-44919) 252200 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 361038447 792 19008 (-44919) 252200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-44919) 252200 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,5,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-44919) 252200 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256169Form325

namespace FusedCofactor256169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 361038447) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256169^2) : False := by
  apply PowerfulCofactorCharts.exclude 256169 361038447 507 [(-44919,252200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256169Form325.verified
end FusedCofactor256169

namespace FusedCofactor256241Form79
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360970812 (-243759) 79000 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 360970812 792 19008 (-243759) 79000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-243759) 79000 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,5,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-243759) 79000 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256241Form79

namespace FusedCofactor256241Form305
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360970812 (-70191) 246440 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 360970812 792 19008 (-70191) 246440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-70191) 246440 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,5,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,4,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-70191) 246440 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256241Form305

namespace FusedCofactor256241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360970812) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256241^2) : False := by
  apply PowerfulCofactorCharts.exclude 256241 360970812 507 [(-243759,79000),(-70191,246440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor256241Form79.verified
  · exact FusedCofactor256241Form305.verified
end FusedCofactor256241

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table256001 : choices 32000 32 [256033,256049,256057,256121,256129,256169,256241] #[59,13,3,5,0,3,0,0,3,163,7,3,71,5,3,0,0,3,5,31,3,0,19,3,7,11,3,13,5,3,0,7] := by unfold choices; decide +kernel
theorem exclude256001to256257 {b k x y : ℕ} (lo : 256001≤k) (hi : k<256257) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table256001 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor256033.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256033^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤361166288^3*256033^2).trans z)) limit
  · apply FusedCofactor256049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤361151242^3*256049^2).trans z)) limit
  · apply FusedCofactor256057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤361143719^3*256057^2).trans z)) limit
  · apply FusedCofactor256121.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256121^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤361083555^3*256121^2).trans z)) limit
  · apply FusedCofactor256129.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256129^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤361076036^3*256129^2).trans z)) limit
  · apply FusedCofactor256169.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256169^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤361038448^3*256169^2).trans z)) limit
  · apply FusedCofactor256241.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256241^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360970813^3*256241^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor256313Form272
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360903210 (-108345) 232288 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 360903210 792 19008 (-108345) 232288 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-108345) 232288 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-108345) 232288 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256313Form272

namespace FusedCofactor256313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360903210) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256313^2) : False := by
  apply PowerfulCofactorCharts.exclude 256313 360903210 507 [(-108345,232288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256313Form272.verified
end FusedCofactor256313

namespace FusedCofactor256337Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360880683 (-202545) 157112 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 360880683 792 19008 (-202545) 157112 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-202545) 157112 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,4,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,4,3,0x22b62183e7b92bb,0x320ef6a000a84906020a90122210048af18c0102c8648a0998a18a0869480627905a349120614a80040880421485129c111624a2001d284800c101423b028825b81101450424040144400209250036000cb0038c012b81715c00000c8c022441200848648080886f10880468d0e0438c41ab42482920e944c1b1331008000c800107020a3416047e32815c000f04e8c820d704005552b22051883a262805a18b02872808800c142a00280c19002050124145801430392c7408d4c58d9402c0814c658810960d42a21096092c029e92000e842381de5200054700510300508490048000c306a9c0802808000016020808000295882000560284c022203e2540a889647a9000412c0d71439041040a68000018c21420402014124212211013000020209430083090246001ede24811a11880240a038000046117800000c2080080084586e01d86490b30243101181511408366b808020444918052098d306ae0446020092570c27808a62c88014100640202648f058408c4a451124420002880421e0583dc4424100002000ac2226c01046408480870081401c2080200c864d354dc80414000a81c8810110025d49de7c1846d44),
      (61,14,4,3,0x1713e6940a59f23b,0x52462e84ad9139c119841d29440e534cd540c0e4c5cd898070d2bf81f2215062e59c1078b4cc103483b317060e46a1751fa0420064101a63016ca94e21407c4b41dd58c0cb7205068912821716213665824aa4807b344324fb404343d26d94575d00482ac3b1a392d0a0e7c02cec10ab489d3157980a0081f5f90c00f8069929a4601353201b9623924e6e812728c3384ac32828c7399e2446a69a4111691c101aadc28841a785b013cd4a1a20e81a33804103bb84e841537948c4c26d41246001022e9a339e555688094b6c2dc04c0c052a88f8c4c81435042ae407ca2298d94284061677343010a14d8ca229f013aa10561409918f88aa50181901da1b694808b5553ce62cba20400312415b2191894f65410b90eee04100e62c0b822c2959e406d0f2c108a1daac041c4b44412cb2b1123cce718a0a61a90e618a7240bb3924e234ec0265640312ca4cb00f80184fd7c080280cf5465c896a841b9a01f38285a4e2c6e1aa09005d7514db25e161016f9261166f0092a920d33642347420a448b0502769818d5dc1691f0142394a9b40632c0413002102fc5742b138307466e0960419968f041cd3a3054227c0fea58700c8d9d193818155996538114a5c10cc41ce44da90ba31250000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-202545) 157112 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256337Form164

namespace FusedCofactor256337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360880683) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256337^2) : False := by
  apply PowerfulCofactorCharts.exclude 256337 360880683 507 [(-202545,157112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256337Form164.verified
end FusedCofactor256337

namespace FusedCofactor256369Form135
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360850652 (-219919) 131760 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 360850652 792 19008 (-219919) 131760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-219919) 131760 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-219919) 131760 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256369Form135

namespace FusedCofactor256369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360850652) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256369^2) : False := by
  apply PowerfulCofactorCharts.exclude 256369 360850652 507 [(-219919,131760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256369Form135.verified
end FusedCofactor256369

namespace FusedCofactor256393Form152
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360828133 (-210185) 146832 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 360828133 792 19008 (-210185) 146832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-210185) 146832 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,5,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,4,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-210185) 146832 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256393Form152

namespace FusedCofactor256393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360828133) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256393^2) : False := by
  apply PowerfulCofactorCharts.exclude 256393 360828133 507 [(-210185,146832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256393Form152.verified
end FusedCofactor256393

namespace FusedCofactor256441Form304
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360783106 (-71609) 246240 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 360783106 792 19008 (-71609) 246240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-71609) 246240 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,5,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-71609) 246240 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256441Form304

namespace FusedCofactor256441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360783106) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256441^2) : False := by
  apply PowerfulCofactorCharts.exclude 256441 360783106 507 [(-71609,246240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256441Form304.verified
end FusedCofactor256441

namespace FusedCofactor256457Form124
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360768100 (-225705) 121768 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 360768100 792 19008 (-225705) 121768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-225705) 121768 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,5,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-225705) 121768 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256457Form124

namespace FusedCofactor256457Form149
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360768100 (-212055) 144232 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 360768100 792 19008 (-212055) 144232 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-212055) 144232 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-212055) 144232 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256457Form149

namespace FusedCofactor256457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360768100) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256457^2) : False := by
  apply PowerfulCofactorCharts.exclude 256457 360768100 507 [(-225705,121768),(-212055,144232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor256457Form124.verified
  · exact FusedCofactor256457Form149.verified
end FusedCofactor256457

namespace FusedCofactor256489Form283
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360738092 (-96311) 237720 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 360738092 792 19008 (-96311) 237720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-96311) 237720 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-96311) 237720 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256489Form283

namespace FusedCofactor256489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360738092) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256489^2) : False := by
  apply PowerfulCofactorCharts.exclude 256489 360738092 507 [(-96311,237720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256489Form283.verified
end FusedCofactor256489

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table256257 : choices 32032 32 [256313,256337,256369,256393,256441,256457,256489] #[3,5,29,3,11,197,3,0,13,3,0,5,3,7,0,3,5,0,3,43,7,3,347,0,3,0,5,3,19,0,3,5] := by unfold choices; decide +kernel
theorem exclude256257to256513 {b k x y : ℕ} (lo : 256257≤k) (hi : k<256513) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table256257 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor256313.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256313^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360903211^3*256313^2).trans z)) limit
  · apply FusedCofactor256337.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256337^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360880684^3*256337^2).trans z)) limit
  · apply FusedCofactor256369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360850653^3*256369^2).trans z)) limit
  · apply FusedCofactor256393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360828134^3*256393^2).trans z)) limit
  · apply FusedCofactor256441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360783107^3*256441^2).trans z)) limit
  · apply FusedCofactor256457.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256457^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360768101^3*256457^2).trans z)) limit
  · apply FusedCofactor256489.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256489^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360738093^3*256489^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor256537Form296
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360693093 (-81305) 243312 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 360693093 792 19008 (-81305) 243312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81305) 243312 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,5,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81305) 243312 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256537Form296

namespace FusedCofactor256537Form336
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360693093 (-30745) 254688 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 360693093 792 19008 (-30745) 254688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30745) 254688 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,5,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,4,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,4,3,0x22b62183e7b92bb,0x1728e12f8000102c204a0400a26980184d12cf0024a09d8113081090a8ba916739420228884203a0804c030c00518142c5302ac9a0a016240805004073301e6a410817041483400084030703100001440cce4138208188358b450058488a0080282204a018011886b038a10cc0c9013961b80420e3202e701d0902888684010a4000b9328060445a0229d64058bc01a8812d1806200471a32b0885c48a41120a286c78000986c21a8800a2c014628000111048b158081d85448168c58bc430208000d6d0ad10d4302069692641b08a1006487c003c6d49084870001042600c4b0204040a445212080c9010820100590000990918200085840e0432480e22d4180b0552cc042511489b82282810342215000154402604082903940061180100141902800100882f07500816143588a683044084889800240512200448046a000911224062114c2998805293204887458404b1a308006806d4002c2099b20346a00520a1185c1d859010c469c030005402100ac81c9812085355010c298504080149449831c10052e040240308030c90010a0ce1808c0012104e2090a0101dc412054044151c5ac03081200820000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30745) 254688 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256537Form336

namespace FusedCofactor256537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360693093) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256537^2) : False := by
  apply PowerfulCofactorCharts.exclude 256537 360693093 507 [(-81305,243312),(-30745,254688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor256537Form296.verified
  · exact FusedCofactor256537Form336.verified
end FusedCofactor256537

namespace FusedCofactor256561Form81
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360670599 (-243439) 81000 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 360670599 792 19008 (-243439) 81000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-243439) 81000 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-243439) 81000 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256561Form81

namespace FusedCofactor256561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360670599) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256561^2) : False := by
  apply PowerfulCofactorCharts.exclude 256561 360670599 507 [(-243439,81000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256561Form81.verified
end FusedCofactor256561

namespace FusedCofactor256577Form289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360655604 (-89535) 240448 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 360655604 792 19008 (-89535) 240448 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-89535) 240448 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,5,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,5,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-89535) 240448 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256577Form289

namespace FusedCofactor256577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360655604) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256577^2) : False := by
  apply PowerfulCofactorCharts.exclude 256577 360655604 507 [(-89535,240448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256577Form289.verified
end FusedCofactor256577

namespace FusedCofactor256601Form176
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360633116 (-194649) 167200 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 360633116 792 19008 (-194649) 167200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-194649) 167200 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,5,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,5,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,4,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000),
      (59,16,4,3,0x22b62183e7b92bb,0x8909c84784480000402690807118003102a1024b012607ccc108140085000c1808c38947036500c4058000806a8b00100da102006800aa1804c4018640980140603a0005089422610240401515003181200008493c0250e61a4200a081002682a00010a004c08d0080510372405b0008821515b02118805c2428c04c14290680410a090020500200a4641a5a64a800666118400ca208e0020b12096271600605400808100024d0098461141dc210900000423042971002848118410241a006f1b12048042ca220912101450641c10029a310020c2a292100c200470142668180028200444224403909080c0000ce080040304589009042822242854b0e9026080002110c049b22120441192111a028100010401749002441130c04211a0808002048004a04f09008ad040a10522518a9810408009040444602820450a080809020c68084410800214ca6c4538308041a048494001094000110f34400822a00e20d8c042a072094a802a04c018604048244230094141770005103003e0a01000b0864402983480082a140084830600104f0602a1000810101028006286c100415860304ae04211a00158120822b62183e7b92ba),
      (61,14,4,3,0x1713e6940a59f23b,0x4101420288181248006492b0020002880054801014420002218580030c212c00804041200a80c06220104120482908c0810c0080412589508008008008a284700100022020404088c02098400152004828600282424082d080280009000058030604c080380480a1240150282c00008a0a03080022880020c1969210404000084201426000214888814348000502a100040850442030a100086018022007c004480400162e000106444790000880003008441a0020144101028987008100f000105008c020202922080282220418e0411408024001000910508380900028400c44c801400140099118010a000480e085044800400120081441038c102220a008224a020201880504000780408070c8a040411402002c1108060000880004f1113040003a340010091001f002200c030800428602110508100042a050000961408889420003214021080001010424b4c1820008a2000860282880001a0a0540124280900e00819030600d000048000a0085a0812120a0030a09002540010c820188810102022000400710a288008008008548d2410080184081884a0902410402230180a802410100801a42186000d0c2200021140400950008a0002006a4930009240c08a021404100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-194649) 167200 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256601Form176

namespace FusedCofactor256601Form251
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360633116 (-130599) 220880 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 360633116 792 19008 (-130599) 220880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-130599) 220880 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,5,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de),
      (53,21,4,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,4,3,0x22b62183e7b92bb,0x1ba155a00420800ca81058806030003b0d2880010610d9381958908401229882258822085960b0a70000102404143001c982a2892210185c80008110931b000641098c848a02008204a450406400024210ca31909300c03302e0220162800101000447880c882006221b8031048c4118c1081f18a040a5105e0a480e0186cc0020b01020800510d0082a94c914b001960a3c8202420839621899804a2505020a04395c400c00800341469080289a110040044a0551a8101924004c132b72a040d8006010894a52b924006521002c9e00207c58240607c2204050282318004055810908280040142890000b088710020404000dc3000851002830821412c290503c04530880fc0360112228030580218011020080530c20412024882440c1084080920421209600080a1c521430e016498010204016015300580010040c2129800a050062015808809c811a0940eba10020714a0800358442144004183200b7480198225b240c00c0d04c480c816004400a40d31050205c125095160000081a80284244b14214544c242344880000804051029000e44008002cc88401840804511910847454088501c0420640000000000000000),
      (61,14,4,3,0x1713e6940a59f23b,0x4101420288181248006492b0020002880054801014420002218580030c212c00804041200a80c06220104120482908c0810c0080412589508008008008a284700100022020404088c02098400152004828600282424082d080280009000058030604c080380480a1240150282c00008a0a03080022880020c1969210404000084201426000214888814348000502a100040850442030a100086018022007c004480400162e000106444790000880003008441a0020144101028987008100f000105008c020202922080282220418e0411408024001000910508380900028400c44c801400140099118010a000480e085044800400120081441038c102220a008224a020201880504000780408070c8a040411402002c1108060000880004f1113040003a340010091001f002200c030800428602110508100042a050000961408889420003214021080001010424b4c1820008a2000860282880001a0a0540124280900e00819030600d000048000a0085a0812120a0030a09002540010c820188810102022000400710a288008008008548d2410080184081884a0902410402230180a802410100801a42186000d0c2200021140400950008a0002006a4930009240c08a021404100000000000000000),
      (67,7,4,3,0x359c281ba27ebc653,0x13a098e89900238081000a8828000a914414098240012400244a04da27198908020004c52c2900108002a82030d1027410e22011a74040810004024a0a18200820200894080421c9b05483926608c078071a2804a034060400290400108800101c02c02510208040824c5022009c01012114aaa3a87088b00028539d022896c90d4008429c80c418c8c42fc2810001400112025083a000110a05a6438a8918408680080890011c001a020449e6865b00a1a8810c41a4036c168b2804064da04605012981422ec586001038a24a00cf0aa081d60040742c301a9006a0200450248090090088c08030041190e53080cc81a902088102394000080581004109a80080330808090210c901004a00101424148d02ba9c00004121080060e8c01196a18c1651840465207096404c032288080023e4ac2601d9010005188c48001400c9a80988889724265a010a930455008c040818002602c2090405408280a0000870230800028c0403a0b0010120880041509000520031c800441240319001800000e250009c0ca07a5041a00454000300a16045a84092220428b186972042000888044800c0050844084490401040068146000d04100211504521008041c26200911123883c091e8160026a0c446683041732c24a404040144190341000208390880000418140c1584045943080e4b07bf02005040344430218400506083100106c8614a801618829422424cc800001008b02812278938590008454ad0c004561a081c065c00d0000004359c281ba27ebc652),
      (71,37,4,3,0x1164729716b1d977f,0xe40a50883009180402d41020c4b1004840007485c0004a18041106d190010824085010403852206c84021400883710e01158008080110808207029238956165901610880018048800490502205456408200d4013048c00147511645cc03001192200c8a5150120542001085901467210c10414810320c202e024889f400202d730141028082134114100a114092002496aa5018892810a42000898498a1900226840a00820c04468800c2028511000890f8070034a4a804147129381011490b1d2520025414901602c051458825048cc1301110081a05880310217800082409169008118149d206308104160542010a22b00070c207024aa9220280000938ea900100088048006711525200680217118c885e00423059089013083016152148144e842041000a430619664449120101830d5440105e38c30a42200a0c041420488032000e380842506146810084c0a20600224465a15000c111e808050042024c03ba00428402535ae841502201508008d1ac4926011940062800f46400127c0a98209831041160c248068880008a80413380118c18809b440204600239918236cc284118090c050700052004040c90498e04146009be0400005210418442a8c0201d483841080e1019c61a88240248000d8444fa1390a140d88420100902314130020302ac7025606044f800208372270080583100560803a812486a02e62208000004105a25680a01541a1000a0ac0c08892488207a1089a4a0201e10480a03c60200cab15010447911650040b0e20900487803143804000d18c00c930e007911c2b310c03104801900181003312b56c21208a0a4c180d209483408051c644110547a108090001c00daa53b17ee9b8d68e94e26880),
      (73,35,4,3,0x1eb22c742790b8d135f,0x300803000048060ef1014820100a016a2a80a009120000b209a440e200449a23022260002080600049008416302122821060e30808002a29425004c000060083810202060e105101020880482030151301898010200d008a028412022401914100005012aa4381300120400502300a00c4a44180000c09011044010e4000241010028452206c0004217a00c0098081008502a1000120428445801080109880869001a0219026230484219000035020224003200814c20080083a14c0008841008101040008d040c620088108309e10222805930409500049c002020013104001a83490514800b10000140439044014224212004842a8506a08404004060800c20281a0108018a06002004a280110040c43011804d42060000040a04571008014200890520200a18c042004021a1320480808a04100840a410014040d2c0210da20804010f2100210a84200427840100822d84201a5810140041289080410288080902642c2010021018c2802005048802140080475112810000030215900c4061181004400a29002003028c008402c0a021800830100101082b040aa109002421221401904e101400004680090504960ac001046400202001c90005481064d00a22043c860840880a31810588001040408041088001942e080080219408026001220204600004c21090623204c202c004b0808c8400c400d110a1024000428050804080c801802f5210001b022510a00404120001384011044048180000c1129180280420500102400640e12ba40500004144c012202410a028805802040088c064540602090088204045043830202040f0803000019005214a2200080863830420a24606341080490003008000032220622c9100238112c826800024480280aa2b40280402094047b8300900006008063eb22c742790b8d135e),
      (79,28,4,3,0x130b409e755186fd2f37,0x2800408444440143004080c4800009802c0101b3ad8d0488040f059280020e000523840008000a0001821032008100241c50d447bc059a09260404d338329140d50200d48a00c00540020001104260048002140010042264e00002001c004030805a80c280012510800404038b1a25130921f455800048040135000040a800850798d854205046989306821172a7a88200878124600005000809118020a3a51d9209b080242b120000090400802060b1828008449ac0210400004140008000284200009f2209810250842020400014080700440080009041381010038004003291081c245abcc0c99a105004008500a40058200009084104008102221051120090baa7950200728140d410895494a71e03192840113504121aba46868703460060101350ee415c6621000801000026404613014208080a011020023c502d88d2500305a83128564110359432680c34448068d519007506921c00002000a412290a00268094e8c0b00f6428b1802008048101041445800b81805648d683046124618020000400020aa86437a8280c2614cc808cd000241420108041100409a596020422b51163c0380204000152080181082a26010200042004d008848010003822085c02000e4177a42618170c000c470a4b211c44dd0500850082e1000000292048024a0421100004430802018006001608110408114120300900880c083000423f6041602110dc0306381004fc66415c911288c50080014048400400a2981aa404391b0c3304c1421a081064a823d43c91a23a30d1b201a210e8146204a64111443a384a4a798942a2a1c0089a80b12441701618d8081d661140401020a0840080b00c171484808a7c891c80a2700019084024000420204048008000818148165d011028459e260538490200080036c0062208014c813961a21012807995434001d8ce08a56912210104a88944a719301e904222da8a39d880385800082022084220000461a40816054800001a08004402acb1856607280e50056edaa18820301701300840800c80818e0010021ef2910410eb04011c50f6003c0081b1492485b00000000000000000000),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x20e002ae84a02016504004835030e63000302052cc12c51227850401000c206249282809d92800008400488d800eb10405921824256422600d8514020990e00880bac00c12300a84040218810028a912de300a444259082608d10230080b48213a8240281a00900014b081406a9401004624148008140b21988a1410866001a8188f11140a0124970c406016a28912810080105e4706a00ec122201c15400d0852410038018921601058090888302062b40080431689c04a8c088ac248962030425041402788240210052209880f1cf4e5200002823a0010a0d00302410c6879824488a08860c03032014605d0900c4209049e103704300883400574a420015c091001142e12402228090ae000105400460664081413a180114c0a8a0e09c02144001050f008f8300220119000478b0442200884051092604040001ac98074c01188326240c2250004114a4e2040106431d112a220110012809ae40150e1c4600900d584102906006a38158a10c2304c14000f00980041608162a2140a52240080448240020e1420f8a10458948182124801e0aa108109985a4920000d40c026c0088020004118fc192460144b8a43444441001b92a02b804080b0c00c0d404004b4902301128c290b480042710604324816461252205041032001073b84d181429088860002b1da401034e1844020480ac18c0a0518012800d180c1006570460884432017050990a40114a8001131021ccc5f0a15000488240e00245009581875128b80000dd8c28a41903009a00c00d100205088303481d90c90434210d950204114809e0c25000cc5022020707ac08281482206704a029e89c42013200c8080a4b108e802800288d64044981926580a130004214413208800008dc02304aac84b0a904024c54108e004994403720c809014183200828050c004290d10603290900213003d1800ac9c29010cc000290aa68d2060889190014280d81162000a46800214cdc4002c0c2002d003c46a08e100840009231420a0d0484012713240b3509664088002858a48434c54a00825b604061020545c15881020208c34803d060084400441049860f20185b8204904140308a7300d52c04101301443003010c609e24c101008140c42d8760148013940041031480142a22140366082e2100654664a20005c0048982202b209098101291c2800000000000000000000),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0xf106e001414438112086491d42e005958200204e0864900008c40042042020b7220254440315082a04704e58348cc21401c3001c001e28d2400802001214268a820600d0040000a10828460092280326440c0e80096a4ce0128214844e615a4408410983c41014bc010044aa02742993240b0d4a28c188088901418c020a30222102000a410041e4a10101141c004200003442200c0a000020930260813111529000a8100200100001618f260c283e001592126041609c00429221b057b2090844300c049525a04680b5100201404a03420014140c08622244135e880260a22520e8841d2212698082106941a42011603464910198600210000600095e0648220250940201001123480180156dc62820ac8c0008c401808c00fd04110842004000200400708211082a020510800144040301208294021b00214081180d04868090008010226140c0404641104081600050182040239024800828022002ef005015c9a5820a3c02010089231020020800490720860245a2905c8ab00c08c01700022300200c39410830c8920ca601480a30010011d5400201c060084008334442c802010000cc04400480e425015145b130a444829caa302501030b042610280400219a42190c0004830304c30a35b010240254870020828012ac882005000a0512cc0a5924818000e0f838000c0924d2819a45029005002089aa400a08200701520120406d62861906060d000184c212cc200100a04121068604052062a9ca091128646d14540521380900118198000402009a111660801080301c0200155c4004004280940329824898608414f1802006220007401881806289d04a2d12030827049004820020462488040201e2800d2c9d405007ba002200a18009204e201020c050003408104413101018143220400800480b090580c408142006c2014a0824060101140008450202a08442087001002000100210844105f80188080118800189a820a31db5420c00962440040201485202209303d4800300004200304c044931603440212c14b042080cb24225c108b825222832008bd6411222308181514002160290140200456803102d25490180611084826f506c224a1001c8341032424d4003e0a183278c34000140020040a8004a54446408320648200002818022116000021001c1440404293c10041280020422206282018c040488808c18a2958681264ca17202a9100401e940411e0c84108112d4339109420a403992b4800b8181132601a2480310a084280001005803020a8b2142400200801218a3c001c0061c0142198960d3907102a0854601115212276820210210011880004130839020020d4d003a15c493082440e11414003b047a4c3c46fd594a6afd88f0c8),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x10910c8390831714310c01bd0ca90c8429490295040b2a9c070046019130022d6a2698d21163198c01c1026833264b84000c041940040184a60a41cb00742288e27020a70e069c200848a80502100100224a2c0ac2a4f2142d2d21e0822f40840006b0321208448589144a32954a01c220e00724c00a82680006871484b0b06c60230c88101a74e812b101a35a907400120100648023640981c1008290124101312082642290062280260000ae0100046d01aa5450093043543026e8914611c41005500a0000c20ec7458010491800db16081c908630292248c98270100e120c20040009042b7192800542321021f20000541142a20228b020008619100388d1a054246902c316011c005b2808301928110a512511600038de635900ac9114040825100040a7107842b109bc5300648e000ad04900021036584009245483898a042d0aac0550e1006026080414a43023001070e0088088a2004785200e844412a288000b3370888488000248178b8425041904498270145a1c08c0b44c4a94801851518986c612949891cc029404021d84a8819a00000801c2180b51412788188110e83007c60d5900a16d14265821208743860b0003596141440002020c0642461054800400035804902368b87090080848462e0400248c0285241ba820004440109c900c106e11a810800400f06000f004401310b00a181901142a120440902a448d8c054a2633109bc42d18a044481ac051048a382082010418039c6ca00080741320890834880d0cb10004044648380550a1895ae68210809d094dd050944704208919410414c48821071148505d9485c808420b3ad48c285500e0931101000469858089608488264170080029b1ce00c104020820e28904501ac0911028c5a11ec846632295018d8912a048110242a14404c0c28068464011007800307801000840ac43b0418049c84011100020aec1250a0189200103a3109080804870e8b6204900d600010009504312130182020001141434d60006830e17082420d32145b42804d5831f0060b84408c08f24145680c21c00800002cc08a90dc201014a019c48c94a431b0c8c5450c0094a9191681881c2d140720c9104c105210e8f40920000890888766680008a2a41110b80250f10022888088038704006206129410083203004385501aa85a1028c8e0951248010d360420004905a800389300651ec846a10f047281000452081014449a804d633d8e000344524528440a4c06080a6d001c403461a04b121502c588e0044c308002068a2022a14415000027c20426215000a4c76a1048001002182438040720c989224a0630849c08346d800c490400d171b82180002805500411c431448bb2061561064805152ac05b1000403a80003200a23004a21320824640412404a08041c0c813620093004024001704ad62c046a40b972c04089862031b0686909470b0000b20a8019270038221c02954a6291448d09108242606b00010817a2083c25a5a142792a1a81a292200400420500a8908021cb0387282072388a2170069c1283290c010014c10180010e932660b2041c018cc6344258cb22b5a200644c03100701caa681054a0494a10984a985ec0184614746084e0984484000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0xc59049110009420502a8400020084a2012a84c1892130927c4096501500d303800a14663902830b0648106844014100004080808001e40a20407091034018804290201840128140941100e068001e2688c0007a02a8384ca09720000318249281e2b624081016010e4008284401280046c700e0e0058013002d21a8454c080e05102d0200015969d401f068193a04224046aa5870880102200610840a00204219d414104488200938000cca0000d006456040428648b13804bc224011050c01800440080525488083450090c4a02884020900030f1009c290820a4970148c0c55900005040c06d4560004880000207020098c8228211500809023800d1000910432a08020c0504280ae00200301200b10220012413010012a105101c0c18842084425a010102048a1050c004232000223980c08250848098188000404482159a11840513932403822709ac100410870368429101a8202c40c83b31090208a2056404c980801c41a14a2c3530290090180205000404400aabe201020562125a2000c0010004511870212252250de402c81111280010801128043a6b000062081824c12127804a66c00001612b1210a71f708804004940d4100d21210c881080140640022832046114242600c017840010120040d91028cd29b0180090503015558515080034829028a8440d8b3464200082894752120166c00024dc68400c10802883545a1c402482041d219a071a3a800a80f0004841a2007c0040880085208262020a08d4d011023e370000200320000148c924f20c50012c2958752808001288382c090438a3320c0068081100800c02320451e101290548149146405044211848202400812069222090d614600c041940cc2ad410000415aa19814c10180314358482224b0240801202090c4211050131449409504a4043c510262018008044080b001826628e10481a0e08a400080a570d4a1a4005182792498940000260020000763e2044059588282023208250800881001f0022c109000780a800ae2c702cc25c102092011c2d15608a008418010b1d920001b34024257148a08002131668d8110a8a04a09600085450d554060504800c06ca598a044d810024040010f401803212144310260a200130140084089842425804158149001008877c7284246a43400001b32900f24241920c082300006b2e100a440084000a444409a013d852252242070c451000400180022d242350204023eaa80110100050200c04804a06561a2942c11c0080c990135022882048466e09811a020ac044a10b60708410041ac87220e01264e45010c42cd420910100008c0c809085208180ce220002621001850428902040402d211082108c181c045042a40040641240022046802406002003a80a10501820082a6104480045800e204808054420a2098c802070200000890003515b01810500004d51818940749282084a1c8047860004820108a0291848051608089525008011000c018504401221e900e468930a1010351300580002998000e48020891041415cc2102002810843002204008870d2ab10122102e4c0b07c015cb4d4000205a0450380819510ac25a006400d003838071b1000a40110a080138403404081236a3c0a4920c6000027482990e0aa02f000188b23c000b038044148140a4010c0204a1008c0160448701022813c00080808100004140110b0409306860a04e33142800e06580540534811f24864248c190aa40229080200010aa050214800444904d1800000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0xe11222c400803c100ab8d928002fc0181042626f038a0826001c88110102002220200941407820a2ed552a0234021021a04140344020b20181008c8010889080352404201012089008c000aa45c1cc00145344a9048001136408c004604d45311b3044c008c048e9b0000020a988e8b12212018053038200400c5242021c021068318000084e62000000431920025318410203804000122230c144a4360178480c10802946481337081587000000190938f181021b0c0090602d6841480a02a54c0f28280181c281051303905080026b9053880065204624680c8e0746b652280820200860044e2496c00220d9650211e2005042808930d02054204a8001200804104110284900a2b03040a0090164005014000000802c0b0d61400602428941c8e200091687528000c1105014092030206802d4002330015004c485822039e93413810c430051620891f4830408458000104a04402238e980040050515a0c02193e03f80a00080059004884c1084815244d4a40e0e214d00d82000630016220cd90107441308502014a0908200807000d50cc086c002a1c009d02400010960218811a505289897a80a0886144d4b02190f60402820008228c74006010080541844805600171014651e11040c482a405140019145200048204025308c904314d0aa02040408d14916400001c0e3401c04c00028060c4008626105005182040031100d9104cb8a42248101840514834203229003810804621041208041010514a801205088c2880000c11430000239002390288a0088004110030205834a41054810042a021400043084ca611a89d2600e40c788480b00900000041840820002d003010a3100033888410d625121c2401412d010624c00200ca507020003b1aa2092d81480a2028560018900900240a04305602180fa982502801901340a80041510801981440000066310134202a02a21a010440810102280043820050e681b68480568bb0013abb1442250000421410592008d400049214002a000254031418882184868987209006a14c82119808c70148120e26000e05e068110518a0253402c28a0926052904340049a0036c1603200018837103081250240112004044682b40864608206620058f01500022251b9005070a8c016582000c015ba002c0120a012408080a2088108c33420a421cae2201012040c890813a50c060400000244a0c06a9e01181053304700969010080208000b82100e4a00008040240448d815b00808340008d02080612801898628002280bb1480800915290821123618000e040a9a009136010c0800080011093002000941031893842309a23080002028b0810400248250490018052138d18864c48a08d1840a0810c2000381104080b80008280001500274051a00295806403636206002403285883890a002401c0414038091800038a428a4084d40e81502c6108809418100b0584548c4982406984019c24491502c2a060a80280cc4080f0604c10800874021004800102a21c210004422105322200980212039033064400001042802848460a960500c00901120000303b0850220202204056120012d48046c8004910400004120228832090180088d2004801148021055441058a6c286608084304c6c220e0190a22020b8870a400290806713862858a5c202000280749000501540401840a04d001884e40208040022818c2045006206808000045382a02520090100002d99488404fa4c282802498851962c9101840b520c3800028c120058a40042a00200120b0006a280f266130035822ca0009a102c01c10130240c208000413060804424800442191422000916380e9115bd964257768fe396),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x26d01211a4440948892014580851048000114509414024100c907442a068261410111ca810118131408524b94930f200c00492410025206082d000a500040905044a803831020c403008b0080c2001345128262040313a004040204108243400108406b08300a0c0042a20c0860408a08400cc8a00d2a54c5a29189008d001b003144640068d10244000aac2e18011509c8045140814a8056781c0406093210438808870262902b7800240050c2428ef0007220e0480c0e420032080c140811446881021008a2e100ad8208281284490388100188d82b10140270012544008c82080482000929480b00110010cc026501482cc02844269501082e10081310838b08100200431020a4b048085100580aa0491c0484080a00420044013001412359101132806000430ca7459400308407504081030400bd14480011000788220214438200020e8302011a02961313541010a30020020349401294720862401002b044a082170530390315210009021050028810691088b021008c0000024a1a3ca5282613c1738818213011b04a01012084ac188040d1280020001c90487104018004590300002ca4a088254094551552008c5f40c0900010010e0056ad2001486180ac8410214481040017c1844801a500f61e8010338640a4f02403960608230002410108fa01f7b80002218a10006589300005881204828040c20285206310800204314c6d99000a05451670029010890c41126070017d53014042000411131811390134409e21036e249020102402169088002234801859018820887880050120472280a09081c80340c2ca200202e4183142092a0040500184801040ad03200768102c00808098201c108600520040dc35128ba0c741220028580a8009cf80102b8600a080088221c86a809a048c1202205420817201000710153002990818060218e00200180c91051440d44c820290803a000531c206c1030a9446822012a201840d4819489000020381aa11440200c00c0082a422089604403208328000403c98009114d13300acc40066229602c740a60880008e0254040800cc8420030144c8145500c030220080418190195ee00001020000286019282629014a808010848002011851211726e140340902cd0a1438d044102444090304b80c0410a110088296120003030a2290d011033c44a094220a304800b090610004cc40085120083011280c20442c4608482191b800800008000c20029820c814c05602c020d039c801200000050b04e00c0912c70409010244a88149460043537200011211000001e010452c82000234e08041386c12400002065800c0002002a09a4300145007510c300008158408291800103460041c49121809000055020a8a08410b284c1a004402400c0ad14651c2100800583104910a84a64c1a404701a99098084003108142000400140208541021ec2b1008a00005c28404158020a8156d404c2142003c6200511200b41100043404803846250400358040400ae2dc8020028480a205c5810700e0040075071182824c41b00060013a144181a0a1c004000843811824096421444c6a0802230304001a11c6208084ba0b404c084048b10c2808a0114060a0306252904406db62406421400948022008418051802922608cc26801008d086829440805c49009e02b0488123018e0c094cd802100403800880116810c48030c08916808110254504172d418160021008405240064101192860122082c0006c433000104402296000101c02c00181402dc080868012800800020545713050a110cc820201364024805200411000a140003119031a0a4141031001540161061925c61041128400192823110ca80f6040288220606820292011a07040245088c6e03035808083014146c20ab414181141ae01309381002002080412210322024434204826340201010a0510009010b247210049208194d260e140200400010192120cc6d0025000000000000000000000000000),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x40004c01280b62500ca00080404411543c501c3477d282320222810c600004120908502c2100001588104109028080001120d09c48a01082c0c6010c01248041104044000624a50330c10f20bb6e28514040044848225048a04400026018881349191143005ad84242980c55683024444a000400082004154c8180561ec01038130b41d8943710d038360143a00a4ec3709510a194100905400844901100a03822018208214860110a7ad244028394c56e65b6820092023964c89214985c230046840083420103c054800008020022e18021421082421105004040d186ea1b29090122a50846c8a120de802a84079e05510041b51b0ea218c4c53d058352ac86408020d0012410080424c920000540094820000e0560610044a8088880800004400bd8010400c5a00020a420115618e4855a8720019643837013029844a83411f8350518517089180000ac040400e80878002010a030440200210a8d122340002044000910008c144140940c4021c80200a20180490862040a00c204808283003801000400c20603451840812c4514a03736c65608090748204404428022901105100068416033491c4043ac00702164287a92c00d30441d0c8cb048585619b20c421812183049020000008002d2c401100200016c0804c0089b00215000a4e03020063042004800630042a8aa5013534b7062809087c440588400288090079410814a000002220c180b7c547829581841a19220101b61626489b145562c708901f0710c2497a02f81da0000a1c0885c06121d15ae06898184d8062163a48f020800038010200000021835cc829305516600b0a10941e8809116180850048202040012c8025100889a000800a0084888004aa2284109307d17120af410508e310003800608401810e248401310084140e0101908c54400800041300900c67048d50624028c97c730092c72114643801702168b4aa1883107221825280360c0a428bad6a280ac9042a6121501f619618653404050880003d364eeb410408eaae3aab8810416bb9365e000088501016530c34c37c0542432a1049a80a2b5ae8a128183600a520c22704608c2a968b4207400e13144271a480671f498a0123055890731804806410000801151884c04038141080464010923840c01083000e0004638850417a824745f0648410a22a900088908028008002c8880452009a4001020209005080c3444808bc14842868033455064a099d60c200000020400e00008207892e342300d90c0c8b03ad45c24301d0881c280002dc0fa02f492184707c048871a355146c89323436c040224c2c10c0d4a0f151f680c182220000029408414f004808a00108d0111f08480a307696564052a8aa1006300090021063002060392800542006c880190081b400020044011a5a0008000002049060c240c211826cc350d090698985c11065801a4af0a134207001ae1011c496603410b0004504404a200a1101102097048083531b6760294511a40810c51603021801000400e0060a080902180281023084900c022802009c2011814814114188004480011020001622458a84200201106028402000f080b8010101a80000c4887450c50560fc4160a910ca0640760e134c00270ad50938c35440212820002d18010400de8011000008088880a91004303503800020948015000024992100804124005820081309aa560d05e51918c22b86c56c10045503cf010aa00bd824289b10852a240484a6c2bb0c58101005044212084214200c3a200200800009501e04021608010b100621d0c942489934e20248020b6d33b5194e0a01125af28440309420820c0220e0280440491080150480414c284548761b92802e140360e058476148dc168640e0401bc3500c09954100208001000291112060b55180ca1210dad0061444c4964088c03200011028905220909100101450a3b6e8278418660529230001101044100924018403181a08402891c858244000080a048410408d40000421a050848241000031840a2202620a5f7161c051e15441101008002980523680a401900010000000000000000000000000000),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x144028e26489202e0601c308110546e040a0110bd0385241090c1088920200058c120403002681020030ae51d820c00912080684091746021c210014003132054548042160002138001020a2004d01600410284222c104558600c0c5005920554214839044a74580120948a881a404300b8510442c50c05304c881c971c04008908c820004c02008b4041410204a034881142133091164f2e13000001508a000048018013210802061664290a1004680807209720f5d080840048a48644588d880214883406e1607454880ae45004041500214d606026243105e60c500802c10032e41238600312050a810080000a02a10c68602404a9348ec0bc000c414006480404088088203400508a8602501060329c1009008800841600092300a000028440049e8aa4020008518081ce183a826a44838041414010008001207c104408a6000268084c0044c2921180200002041a008a5a399009154428281c8860205984240e8310609b82402a8cad90201020020a7120010000024f0102280680eca0200412118c3025068c045a3a0060040604841094044c4a051040104508054c04cc901002119d2c8e40c02140119dc98502c2e808403a000d80012501062940c00457872a1c41b00e00001100800502aca009092041815025000001406300066211900041286202802d00a320400602603e2d1027a80104002c1910c94400424801080220005a470a11020492050698000408842032300a10120820840600084812200ac1862980044020600500214910de00400030c210808864f50c083811e6055400840960aa312222080003100404200882004680040580461a03200008b26258083002f4150850895198010588080202938400111a02d0018804180020320a000041020f7400600c28201830000220a22740089450012400000406140910e30040702209a2ec07221a803b8c90800000f1408801f870600a1042444ca4a118031800526b5150d0300023b204a20148823730296268a58012515081060010c3e161a209e9390802401109000003083b8540c1020220400a200028401081084980072081a08085008f941308810a202c004908e252b600036a5238849001a022840886414e880508082c0827000c9084084010a00022801022020418150ee0860040048440120084e4bc822c343e18400304085452400d28b234a0676208940229026e200060585456b25000c600c4292991121042803070fc00881478000008498ee00ac22701b82c82207010063844814301000001240051488017222822000060c020a180300177820410000282602000c1008c005a02c440010e4a020080ad0400cc54885085417a006080d2226880002602c3100d01000b1002088021010046000082222462a83485080155033c40e0818579308808401860001003d84494200500302011000ca30c1a8022409080030108208240428062602108810000cb0502490204428712d00022008400921021149844c1a0010400af2045a3e022030010262805a00a0230a410004c42330006301400000520540c1024848029aa05000804400003806c13c2a70f51001814a3040524000d8002e01080ba1a050c9dcc401420181389a5cc42004049990195008510001045029191014841090301003022e2d1018b0520618c4241002029a80b00a204079200000400247282082040204da98aa0120ec830460b81210cd0203089c0a0a11544804ce0d28802c1020000200c424a1910019080b2000328811041f024000800c01414100e0912b20ae0c39c080c108002012a8bc900110a0000280624800341080088048041ca60304052030a88500160208808810100930814118001e81b8964a9012030b1802a02800008040a8502460030e2433a60041a008051833d046123203035942005410100513a80895170343b01608942008d88d1130928900108085d782748270080b1004284a1134302008426400c00900002885410000643a793444866421440896021020414101688020190002098848c0101c749c089906501851a110450e8061012c08a89482400d1729104e0942155024d0051818030d5104122210a041003405900228204000e42000342100951502646001400423c2031744810b008244801820dc52a86002040b20060102418d000202c8884184841250e05e844028103b150440861c0303a024893238a0115a75e89ae2121f33e1211d645eb96),
      (127,45,3,2,0x172a099c419697f17016967dc66fab17,0xca0a0a881ac048118f3280d04131190cf06e82c6204468c00944d28090e081294000110240221010014409093100c44055209c5c6886701424803a103440d22170002010d50000860000c10430014501100088080121802492808404290809010018008e18821341008201c0814000881319240043f211d016c848143d8203a8138840110b0b80075c5b2005c008ac0b150000002c008108539100008808c01ac523acc4444942068c6980c009a012092182200060480048022184214020805a132e68e05c4a0c209600662038024801800021420000e8542140c804010510680022240dd042840993a984a1c1ade8c0018f29610c30008812adf50601028d429d528414419200452182998c0325444a89ad48e292000109a8450065622802c88402f01215aa813912821097c15080650993a0808000000024700020681494c00102bae04050709841c00926acc2014e70390e25e45078101030b2411081828910008040001280f5000640401804086104034204a40802009c001240213004ec15a48480d8014210665a0460ac281344218f04541e4a560013f010460a000001e468408700461800202042800a600889420088002c21100c00008008c2c005c1104001024f0000081148050021081460a082a624a4182251f900b22ca8120510906b04531b648044c6865051544070200083627daec9940b005085028801008182c00494010410010182121a4051180cc351b10660b0a1381003c3097a124e92c08080822ca9008435c8981110109064e2614c5990405e0ccb0602201e0803a8482a44141c0649ec055142e22004d2e0c09220065580218ea911ccc0014000058440c4440082204c418048004000141102494b85440042004a20004630120484028470a6a08e04811ab6d5904b9070a00801a8044564d60a322839202222004500a90c0080000003523088840aa110d4158007c122d60c11d49028820120010548604024103450210400008360046ac98100000a4800180000a02186a108131806010445e68212859c3500300042140120b8000510860810461124c8b9814300c44961693ca0c08a00050500881254d00b1b4cb240184a00736842009408142110012021c8418180040a0c62098f10100483ead50090191a01606001200c01a141009042013880800184080a00a0000156101640180260150041284000050181400a441088124460006c160080c0406910040000604000202d1054103100182b12a0080104040200002ed000001150210180982000098004110c1010608200ab0041a8000840a002060900e003121c80eea0c0046696063860214097248112e0eca845da0804604944e28b0c20110908690a344f08901985ca090100200934110205048402430000b33a3820b588042280004885340c95520001050000224081805080441a1150a84040800900804001c004f002009241b0020b291009088001040240590018180e1a003381234082f050851103ed03802385e80211a6882c04b12aa98229081043176c23249054610c5288e82060a04086054281829e8c8e480023c821512193a1a180090049aa14387c26940b1052121a81c10f861909800820c4701540479c8801fc004a0825ee6810488cc49812289a0080018c010021014008040f0288440e0c88a0105304f42a7220c184ac283000c609012044180001a8830a400080180800013002020008394810b000583061008701348099000434492d5a0aa2cda0089808000009120101082612411044713988896e084aa1c4a4800021027844321e2700212e0018601080a6629a3d880000808009420828180328aa000a90814108184dcb083d8a442202c2022146e455000e2080011490000b01200001c42904002404040400001013888246c12049c2121000d918a4121054212ba043674ae81082466c8b01285190a9996080021082040044a08800806061410189102040420c008106880881021190481400106000080300a1040908031180a404a8000040271c20001014e45041400122000200490f00e020c112448001090008000409481cee0b204201872148a0bc0289b2004240100811008110016503220900000005088080300e013000810c0a45c0136022800102022001141001208d04418e10da60c7e9620138052022501010490189bab205a40492381062280181d15388392282484001a4193251000ac78b6b080a004002031a04001210118023008092040200e9300840a110a401010800409048a0042633da903160502693c00b46aa723c8c804160d501a081a20010ca00882126216f038800001800410000400034800803040082f0200164011001a29100a2c10047c1598440d4244e1109b09000ca084400a044020a0000899114040210c022108c0e080010121015022010230c4810802020009308094a011000501002008004152040884050141b10101458011400004a0058001000164103280afd0c096056088111443224448011df2300113001008509000801420445010082c055b844059838480225c458c25810a45471a0020000000121b100040900980d801828084302c50090b9d28e2a51410850a3200100142048042200444700001080040a000300c4000270808c65443e2241280054080a0f218e015a42a05e980e00a62148292008f4a344803ac8c62826211808e9b7043040090b045c20d8080301080148a4004020010a00c02baa30d42642cd087a8420218100e1a048a210202c00403087c0110182080100811046004980092008040208438510010100000000000000000000000000000000),
      (131,101,3,2,0x22a273a784a132c03fcb37ade1a31babb,0x511111001b08000035240001581490000824604645a3814227420800173a8908801410014114810014158a0c040212090020769c0c90603c02102010001000000408004110400180851108850304d02181004b00008c7244e4860e48e84440c138800888a4c45208081900001030008803208027e48e2b025a881340208092001b001d9000185000100282040386098150504021699302800a280cd0114a493848c2480000e5840406121a100301004188840020008004969448205240800244201010848c94200020d00000504828280906c100404088a209242062da8484c932084c4b010b024001100f0c018038005c010042080825800000d91011010c9990000021180034c0100001248cb787454a690840600b2007033d0301000b40007266e01c912c108b30c0c60380d0228c18026d80a21e00210620204000ca100426180010e48010902600300200b888c024004244300888039004421241b04768110019609482984a07461410a3a98418004324024b2084c5202098c54b348040a04eea40820d00059902800a0320400014c24040085920109218a048a88080918a043aa49293089a2403a010804841004156000714000149000280810a0102090001050a3003548812800533680c908508005158009f2945400071c08554a6813311a989000aa108a0104203c30440246219305d22b102010e84620a4c8401001911f38a38490009114027a000814000fcc0c1a800500048400028480000008401847149500286088110208c000028a006288045a210082600040088541100142020208044602015482810500c500468c1288435101200e8541300abd1419241090208200080003e001c2001258022c02010c040803289002050800435100700003017090e35085a413402488509c4010400101084200020eb010504741141044424262043a0b1c19803038342816050004581010a0054b40080c000202042e4a2000200ce0111a01c11008818060080134e9912000844090001000790108000005c8060104022402001008102d080810d37014e2045c8122840f840384010b0b00e00808041a00800002800520580b41b0020022060122e030023002000388b800802890141e5428293050e041d21251004c603b1c07601848359000368200208a35001300d80f21220414020004040002081c44160222c0210001481220048001460c1a812092049104cb90896414020bd80440004a2082040040842a104010ab8410500c01a0480610a2500658b422d08c48969022123b9c890042c61023604da90000900210e041098502102400203082600046212900026006000c800c233200009010a00812110444889a0100a800406440098026710908004064050000a4c04c0002008100044014006a80094281000222409aa11069181581025200090840a0088000021040881cc10d304c0244026800080000004c7009c0014155600820011002600000de130200a4c741c000a881c88050083b40deb5d0103252020810000308614b84c40031454a51804842e0058c00c4ac2ac90094b0700cad0304008103029c81d62a088045c8a59043e082ea21059020201320c47012141498084704c999110042095a10008802220139464006116433d58d4e13a000004033206218c3ea0845141e330008d4200800205020009b00c0044213061000088210480c2232800442908842204ea4100450b9a05520009b2a2400558441911001020832010041002242b000045481702a88d025442802a8686b06114220100460d09a4808428248c64861888ec0700a104023240245308854808002180020019208020001820e34080440200064803b01e80880a9204006b0140423c0a23b850e4a210000433c14c1190160d8e8ac200300802610411080a88020c0318400c800827029205844d68c6090013087813500080245206414306794040a10d36c080a60cd350b089458230c10a60b0100021254b11a430068808821200b6408da4ca1a0014048485c4002842020942000052480107ac6800e009c51c3940308c482100031081204414820a8030004000e05a0902400a02399e180857884034922000b8600700400bb4080dc000f29e081401e146848a220043408081085094282140060000e0314688202182a1400b9f4b482b5000004a08840be4e04d40514005902032583a0179c4140e10430080208a098222163b40b900545c0424c22354060300033a8014e00101a02109051400000020a0a592c024f42a006107800000042001030020c2810500801c035400210102a2001040a9440200a4880820500c20a020400841912240651468d202c210c10c2860c6860482108017200947404248728700cb052948410512000020028b1420c0008800c81186141002240c099830058a1647226500ecc400c31080600430110c53061800000480024111810020a002146401840400809083810845004300d080b00210053054280000218988513382a2018c0c4414d048222a1414820c42c48200ac608349872471006120240e010248409064030300000044944006402201222000a1900f00a80003050520149804210100020140201cda420003a004046db040014c60d404905d50422880343c0570a1b01109004004455423e0c185082c000480c110103c1064040404002d4993e0d11174342105121205000081500490fc3012c1521606008a80834e900c59124006830880189030d050e9490a15013004a00d002282102901221080802406143aa00c00868832530a980c04474600420015400050012414001524515800600c44a511da224b5044a814a2188240009100208108241901021102800980b3200049464c0146c18962088948d1a000054c40c0912085c8ed3a30501000d018422e01610074c930a500c0148a88a22a9a004800000020862145a22001010103092338145e8048a81b082240417000e0c46a8a05d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,3,2,0x1a74fc92abc21827733b90610f5524fcb97,0xc466237cf78556d81a34162c0db550f79fb6068d058b036d543de7d88cc46f9ef0aad50f79f623311be7bc2ab6c0d1a0b1606db9ef0aadb034682c581b6aa1ef3ec466236b1606daa87bcfb11988df3de155b6068d0c466237cf78556d81a34162c0db550f79f36068d058b036d543de7d88cc46f9ef0aad50f79f623311be7bc2ab6c0d1a0b1606db9ef0aadb034682c581b6aa1ef3ec466237b1606daa87bcfb11988df3de155b6068d04466237cf78556d81a34162c0db550f79f76068d058b036d543de7d88cc46f9ef0aad50f79f623311be7bc2ab6c0d1a0b1606da9ef0aadb034682c581b6aa1ef3ec466237b1606daa87bcfb11988df3de155b6068d04466237cf78556d81a34162c0db550f79f76068d058b036d543de7d88cc46f9ef0aad50f79f623311be7bc2ab6c0d1a0b1606da9ef0aadb034682c581b6aa1ef3ec466237f1606daa87bcfb11988df3de155b6068d04466237cf78556d81a34162c0db550f79f66068d058b036d543de7d88cc46f9ef0aadd0f79f623311be7bc2ab6c0d1a0b1606da9ef0aadb034682c581b6aa1ef3ec466237d1606daa87bcfb11988df3de155b6068d05466237cf78556d81a34162c0db550f79f66068d058b036d543de7d88cc46f9ef0aad90f79f623311be7bc2ab6c0d1a0b1606dabef0aadb034682c581b6aa1ef3ec466237c1606daa87bcfb11988df3de155b6068d05c66237cf78556d81a34162c0db550f79f62068d058b036d543de7d88cc46f9ef0aadb0f79f623311be7bc2ab6c0d1a0b1606daaef0aadb034682c581b6aa1ef3ec466237c9606daa87bcfb11988df3de155b6068d05866237cf78556d81a34162c0db550f79f62068d058b036d543de7d88cc46f9ef0aadb0f79f623311be7bc2ab6c0d1a0b1606daaef0aadb034682c581b6aa1ef3ec466237cd606daa87bcfb11988df3de155b6068d05866237cf78556d81a34162c0db550f79f62068d058b036d543de7d88cc46f9ef0aadb0f79f623311be7bc2ab6c0d1a0b1606daaaf0aadb034682c581b6aa1ef3ec466237cf606daa87bcfb11988df3de155b6068d05866237cf78556d81a34162c0db550f79f62068d058b036d543de7d88cc46f9ef0aadb0f79f623311be7bc2ab6c0d1a0b1606daa8f0aadb034682c581b6aa1ef3ec466237cf606daa87bcfb11988df3de155b6068d058e6237cf78556d81a34162c0db550f79f62068d058b036d543de7d88cc46f9ef0aadb0f79f623311be7bc2ab6c0d1a0b1606daa8f0aadb034682c581b6aa1ef3ec466237cf606daa87bcfb11988df3de155b6068d058a6237cf78556d81a34162c0db550f79f62268d058b036d543de7d88cc46f9ef0aadb0f79f623311be7bc2ab6c0d1a0b1606daa870aadb034682c581b6aa1ef3ec466237cf606daa87bcfb11988df3de155b6068d058a6237cf78556d81a34162c0db550f79f62368d058b036d543de7d88cc46f9ef0aadb0779f623311be7bc2ab6c0d1a0b1606daa870aadb034682c581b6aa1ef3ec466237cf606daa87bcfb11988df3de155b6068d058b6237cf78556d81a34162c0db550f79f62368d058b036d543de7d88cc46f9ef0aadb0379f623311be7bc2ab6c0d1a0b1606daa870aadb034682c581b6aa1ef3ec466237cf706daa87bcfb11988df3de155b6068d058b6237cf78556d81a34162c0db550f79f62328d058b036d543de7d88cc46f9ef0aadb0379f623311be7bc2ab6c0d1a0b1606daa870aadb034682c581b6aa1ef3ec466237cf786daa87bcfb11988df3de155b6068d058b2237cf78556d81a34162c0db550f79f62328d058b036d543de7d88cc46f9ef0aadb0379f623311be7bc2ab6c0d1a0b1606daa878aadb034682c581b6aa1ef3ec466237cf786daa87bcfb11988df3de155b6068d058b0237cf78556d81a34162c0db550f79f62338d058b036d543de7d88cc46f9ef0aadb0379f623311be7bc2ab6c0d1a0b1606daa878aadb034682c581b6aa1ef3ec466237cf786daa87bcfb11988df3de155b6068d058b0237cf78556d81a34162c0db550f79f62330d058b036d543de7d88cc46f9ef0aadb0379f623311be7bc2ab6c0d1a0b1606daa87aaadb034682c581b6aa1ef3ec466237cf786daa87bcfb11988df3de155b6068d058b0237cf78556d81a34162c0db550f79f62330d058b036d543de7d88cc46f9ef0aadb0359f623311be7bc2ab6c0d1a0b1606daa87baadb034682c581b6aa1ef3ec466237cf786daa87bcfb11988df3de155b6068d058b0237cf78556d81a34162c0db550f79f62330d058b036d543de7d88cc46f9ef0aadb0349f623311be7bc2ab6c0d1a0b1606daa87baadb034682c581b6aa1ef3ec466237cf786daa87bcfb11988df3de155b6068d058b0237cf78556d81a34162c0db550f79f62331d058b036d543de7d88cc46f9ef0aadb0341f623311be7bc2ab6c0d1a0b1606daa87beadb034682c581b6aa1ef3ec466237cf784daa87bcfb11988df3de155b6068d058b0337cf78556d81a34162c0db550f79f623315058b036d543de7d88cc46f9ef0aadb0345f623311be7bc2ab6c0d1a0b1606daa87bcadb034682c581b6aa1ef3ec466237cf785daa87bcfb11988df3de155b6068d058b0337cf78556d81a34162c0db550f79f623311058b036d543de7d88cc46f9ef0aadb0347f623311be7bc2ab6c0d1a0b1606daa87bcadb034682c581b6aa1ef3ec466237cf7855aa87bcfb11988df3de155b6068d058b0377cf78556d81a34162c0db550f79f623311058b036d543de7d88cc46f9ef0aadb0346f623311be7bc2ab6c0d1a0b1606daa87bcadb034682c581b6aa1ef3ec466237cf7855aa87bcfb11988df3de155b6068d058b0377cf78556d81a34162c0db550f79f623311058b036d543de7d88cc46f9ef0aadb0346f623311be7bc2ab6c0d1a0b1606daa87bcedb034682c581b6aa1ef3ec466237cf7855aa87bcfb11988df3de155b6068d058b0367cf78556d81a34162c0db550f79f623311858b036d543de7d88cc46f9ef0aadb0346b623311be7bc2ab6c0d1a0b1606daa87bcedb034682c581b6aa1ef3ec466237cf7855aa87bcfb11988df3de155b6068d058b036fcf78556d81a34162c0db550f79f623311858b036d543de7d88cc46f9ef0aadb03469623311be7bc2ab6c0d1a0b1606daa87bcfdb034682c581b6aa1ef3ec466237cf78552a87bcfb11988df3de155b6068d058b036fcf78556d81a34162c0db550f79f623311a58b036d543de7d88cc46f9ef0aadb03468),
      (139,84,3,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x24a0981ee1a5888109003498a002e082450108c80430c1014038320084400a60004048440008d00a2140c44004a1a38010100803c805009a0b2380cc0708510e402051f12106a6af2056106982087016482418c0401403c4043404a35820421e2008a002c6c0bc5004c1880a83005402c3e21c431b234406a000024e90620180011041808420041008a91348a00631720a905cdc8002c0352049904034201011800884e28008448c8008010448090026840224c3815103420398d5a06b10c000001828100c0060c0800443488154d002a06434500480165c08021046d410b6c11ac9000000001160721040200654e205510030d204825003150404114218100000088302355e098048202c9c32262008e54a950120001840061000a041c8830044204001c9400a4240080749448100022010c00a01600022e8094090110c400420942001082e15001181ae5503a100158d690599500128600418100d0c200124828010e800d821008000000a1c00614918390000431000aa0401400e808082204000941c4040c49024804500c260101f5f7008f282a800104a03727080202810004006a88927002424881a85867125020c51a48c086c22100040120185100484080040cc008002420a4804c60056000280040382c9464cd221700024d58085220246090dc1440043815263088522f0d19b00889b222000086309f400541c00812d2f488406d11490002a211c0681201090540e44238300c14b668c200004608900104311070212c0209120021000a468051005960000018043126016005d023812418c86c14285200008514a8a10f50d0044c80a514a004b6b90e2820c802046fc92490001290a0822c0641180a9904c9484da0094040e2a03186019e2061090784911402088620a0a08a9800850229db2381e31021021002820440141008e003112050645111210400904082400d028cc205a08110002319423480050093430f00da013208a0b2308e1c20f01644bc3002062b3c05142500000500802c880660462024080800032280449203a46840880630a9b21446094c2a044851180544cbb909a93052104260d024424800006291890c8eb5040087b80102078022a68008a1889194454ae140904250104e8fa00828040002028a020062035008845050ac203100141864d06030d4566941a19120025091a985408130a00104004041068000130104d2644834250088c068230845a1247600868a0080253203602a19c10a4d8f60606280200c2521000d8582804041440800480031804b32110a8e44108d00d6084d0600810c2170001401566181271220156a8689d0a540c02108000e0a8202000acc00c040482644083681969840881900828241148e291052bc004221a084a22cc020001480090880208014c0000106024009009a60008128380c90123141c8100c08294430080072010900200822033020a1032004824602801004a8180402410000443489d0608744a00024000040484a52c4ea400ec086ca2e0d80c042240801102521e50317128088108718ac4400c940d002521c200ee407480300a110c0aa0e5141a008b152c320e1001281c056425cc004e2880c22482c60124e1888000a124124b0417dc004411082a300600a42000d98008160a003a02004c110192c408049c1a9020a99e299049100c450080b0180812940000e1021080ea91201cd08c96252210c10005404823158800c1a032800c000045800002001352720a00510f30000b093028065010e40000010050d80104141006048e0288102002240120194010092020810c0402d83008002a006035a60408a160b01000000104b0006a001048719a0b2c832002c1002c50a81d03024ac44204b4814119044805394822061621d1023941000420823520339a000211d5862bc87285274115409494bc1008a281990d20c0500081544041180c0c29e0d0c191002de0b02286004a4014050008215184040d388800200807133412e28020815b0248411c1c325090811810004d1c400100400084020a98096220d29c10a80412440040984000000e2200142880bb9812d0828183912488018882818b438002100000810240c21450242214a4105428a8008000114262525001009600198002a432429048002358612e0e04e65088a010a52812a004400802080120e0c00200842e08010020008c44480441d42e082b795519d680c00502a9804284324000800024088504b01420100a18178011260200009208406084e1081320484003862220008840000a0106814090008a800107600503041988d000003d1950521919185f16440040254401915000a45c81000004400410c100200840b68114420564010240000c0800016225c006308828012451b40711000a01886540013330f4e6681288a4604040130d05c3200d60a54c320400e030000032340b8900812400110c022420282058d0800005104200100222132419ca88080100041a310419d000068020104811083001844310040401048031011006a14a0c8415023082e40000030058020210052856c052204600ca60d00282e2e3041212740041401d24146220c886320a8584005d1b181000080c24854800022200800b8270ca012908102810819101400001106004b008433404851040085ac4ca0c000100c0028081029029004170227301080a82220a0000080118904211241403702b709009a0e184a814508688b530538a28843002239a1340305800002006000000c8405c9140092209005039189c005022823620018086680702000000816e86201e400f5146808018105809c89142010391202dca1418e26280b0ac504802290000801ba209c20c934018d8d0804cac60c80004c2561024040080050182818202409152c6b5a04174cca52053117018040000800d14171021a4c60049732940528800440493b0dc04021819508685900d80060ca2491070212188808005200240500906549040a0030101814e61040034a0135a20e6403383c48014488a11120229482ce4280607a01c1aa9004100108000a645288022164108102822806212a8c0079b42cc100019c09000181fe11c000f00800644200020c2001480514c820402600506500380f1120841d64e70447a3a020c102801048408800c00900042ce0088201c342aa562414c00470e80213200843e2000b08200a200000105e0ba00918d000078101480112040640001bc0ca00882101004400415041b14100220a40022800a0051038740021100010a1c814012020494040928107198342c824b02019b0a80003081c2322c23020c04851acd00545d80a586284410608002c010a60012054088080a0110c49208480000000000000000000000000000000000),
      (149,59,3,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x8084a0a2018896072201080100421210288012e1318882283148a648028201000899f0107a30141a28c5240940a420d900551c32804122410020408a1028410a0480c8603000e8c00851c140020c108500880821a00c102883041200840c0004a1030010626003008112450825401104405284a8200864109084002f011030040008090428486443298622e7800c400a5800ca22b440629820409a801c1002a10014029080040002811138281cd6a1419102021142010824e9ac02466c20100316104000780003ec52c2b68c624180e60930b10414080284c05210785820d60602428a82218715b00607822221a202922896189a6740020c4224e48441404110031da140c1b20083182008a03c124488900872a132432c1001842220291823408011048020095a0240400022b0a52000004007801036b5d02088000002500c025464098234b0c0c0a42d0442215198048811000801081910240c0490227d458000056408112784800200011a00681000440921046038621315d9001200450208651c445300d0306502010882601c50000c00500500501990182f00020d90828909e90d4410082210af1000e40602088174000020038202009c0058438816139a40420241024901000a812044202c00810016108010325202024410120a0298101a800800c11b8287201137515600e40026028700111050020d000432000804048a41c1111480404871880a2100c08000020a318884b23108120008004d0c0020a085c8142c00100020008706801820020a201c48060800c0460022280144808a29318213f10408800c0823d860308c2048202d601d4802400c5040050003412040004708057010821e80064410447000005140246b7a926aa81121441041404270c040401020b00818084c048420240b01892c4810404004428890500080142224800600201c5500200500404a00e834005848c1202a11033a130c414018610d248d0882c42840042002816800944018406903044040100010cac009a084882d0a0432e4f01220e9689190e4816180a0899189148076e0001302093045048480304e023400000407004000150f041add0430906154826188210066141009c010e680020200713f8004e0ac6246a02041b3110211448042d0080000404b0202700c0190b00c00000802553490808880400c014000caaa800324024844000004221409049001203240862869c208c0062b298442922110c46004d0b20342210004802500009248048018016352c1110092100004593008082422d1e0853c1a019483b0c82008223640040610402038476a6c9008769b4228310c6000991160ac8300e1c0a968c160039812202445004b0002230040200112602080cc624404040640080080088d151030102501084402408400032200c02114e625e2428f48e60e05400814403ac006f2522c600c5686089800a052a3581988c0090020842a220e0a15152d410401d8001829861600c041299301b140cd682a60428404d2e1104588032e0541ba20089012562308346074014a012a0920520008ee812463000724001080a006ad8220001018a57800000aa52a1440420a520180c122682006658c01c18f810ea040044900b011c00002408008005c01000004280a128230ac40100d200ac080410256441104342a45800150220171a008a48db085cd00000321165073883de8020450160c11011c88011a8502800a602c142020280420104802131900002000003040204150558101505015153001043000124864030000003049749014088804aa301011a9483c9030a0b0905e080521048c002840712056e61c224002c4712e6200025790008b508604013800a845030a1208c3a51e204080008418c01402282104e1203226204a000f024c4e24400190012201462c2d5c2003039ce060021d5a1a3140224004c00112391920784029023226024390420a2014018c10800081003c52e188242860510a800e40103085688004f52000233a4711a001221c33b50247010a0018904250083d04868286049e094ac404062a900c881404974906000000601309240006104006545405054040d5054102010600000200004c6420090402100a0202141a032800a050ac400894404418340510200bde08e705344260000059d086d8928802c74022054000d12a161044113720410081a8025804011a8620a4280a100000401d00080081200001c4068049100102b840f841c018d330020b224180c025282101142a52ac00000f528c04000220dab002808400127000431240bb88002502482a402940170316086235240488022ec1503a6008d10443a59010a1032a0b598146c064ca4101803430ca0c000dc010415a54542838222a108200480188cc0d62a502800c8830b518031a2527b001ae011408015038338978a123d23394420180226000108120118840520406045458880080080130101011231980820324400201006220006900511202240cc003418b4a81c380609a83444c800318460a216cb708049b2b710e020104301001362208020986e094c02c1e5083c5a2120808064d10000464804441a563400c009009248000520090004021602685900311844224a110ca6a30018821db0a30812602400490481422100000110920126000aaa9800140180100888084965520080000180684c018072020690100000805a1009144004466c10202b1231a839000fe4700202000b38401c8041433004208c32095430486105dac187854000100701000001620390600909051060820640003b7009448c4c88280c3409384c48b4b82240793a610285a089082c801a9840004110110604b010c0114800b40a00210010a11a008589258430c014118642e60442a0241890d04160b80290100500200551c020030009222140080050488a110010104091a48c0681202109019080c08068204010101872101410411424402ab24af6b1201450000071104113000bc208447500871000102416000500105180120095c015a0209021886030de2081800881047e420c65a288091400a22003101800830091c022820020c00b07080020004001a1409d08282001859000800240846269088c6282000008180422808c7090100944441c1289010080026100058200404440070a032001380354576440270a0ec41880800ac040ca02824041120202526040084340040801a02110240a800404920412021012ce43408e10d001c802020e002000017408820300380047a8422080411584bc848a084d820007a8c04cc05005005001800051c03208840205302058065111c530820510024004dd464230e033042481100040b002c4000200090f2440813500000d15f2204901812044c0840080044089004c54221105a128181869620c81315201805204000088205d6b60400f0010000025286a2000101202d48020090440081620c4a022210c0040a612642a708048891241e0288020c608026c18142dc600441014110939221182001732c8c348a24a022c22220f03006d470c220a8a1203035820d0f04250190a00814104686483380c12318b6a1a51be0000f000104346004021b31201acb9208402144202044c142b59c0a0e4440a040100084a0140042a0041c00ac81020ca30114a229800d28011800f3a230ca6113090a10481800100604407a001084841308020a90a5011044015208512440806003230400604290001810802410608a041802c2080880508418200141c508018b80060309809028410a042881020040224100a61c55004d8212814812518a2c14062f0407cc88004020a0093289460a2088c643a4408a0424210040084022703488c022829080813d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-130599) 220880 792 19008 256 classes (15,20) 395 395 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256601Form251

namespace FusedCofactor256601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360633116) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256601^2) : False := by
  apply PowerfulCofactorCharts.exclude 256601 360633116 507 [(-194649,167200),(-130599,220880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor256601Form176.verified
  · exact FusedCofactor256601Form251.verified
end FusedCofactor256601

namespace FusedCofactor256609Form60
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360625620 (-249409) 60360 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 360625620 792 19008 (-249409) 60360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-249409) 60360 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-249409) 60360 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256609Form60

namespace FusedCofactor256609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360625620) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256609^2) : False := by
  apply PowerfulCofactorCharts.exclude 256609 360625620 507 [(-249409,60360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256609Form60.verified
end FusedCofactor256609

namespace FusedCofactor256721Form311
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360520726 (-63279) 248800 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 360520726 792 19008 (-63279) 248800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-63279) 248800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,5,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-63279) 248800 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256721Form311

namespace FusedCofactor256721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360520726) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256721^2) : False := by
  apply PowerfulCofactorCharts.exclude 256721 360520726 507 [(-63279,248800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256721Form311.verified
end FusedCofactor256721

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table256513 : choices 32064 32 [256537,256561,256577,256601,256609,256721] #[79,3,7,0,3,11,0,3,0,5,3,0,0,3,5,13,3,31,23,3,223,283,3,7,5,3,0,11,3,5,7,3] := by unfold choices; decide +kernel
theorem exclude256513to256769 {b k x y : ℕ} (lo : 256513≤k) (hi : k<256769) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table256513 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor256537.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256537^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360693094^3*256537^2).trans z)) limit
  · apply FusedCofactor256561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360670600^3*256561^2).trans z)) limit
  · apply FusedCofactor256577.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256577^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360655605^3*256577^2).trans z)) limit
  · apply FusedCofactor256601.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256601^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360633117^3*256601^2).trans z)) limit
  · apply FusedCofactor256609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360625621^3*256609^2).trans z)) limit
  · apply FusedCofactor256721.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256721^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360520727^3*256721^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor256769Form140
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360475794 (-217569) 136360 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 360475794 792 19008 (-217569) 136360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-217569) 136360 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,5,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-217569) 136360 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256769Form140

namespace FusedCofactor256769Form295
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360475794 (-82719) 243080 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 360475794 792 19008 (-82719) 243080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-82719) 243080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,5,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,4,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,4,3,0x22b62183e7b92bb,0x255030089280131a9a48098c80002e888041141502c04001489430527000a00241341392401208301b081623a800630cc20c4024d1094500510b0278600a02ab00008910b2204e0030ac0d08505002781515050283240584048129020409d0d402dd2006a42220c422688c0683000492806e200804854b8201044c34000480141a906a025a811442181040e822442d03802400c0ca9013012004e0108820a04c2b50670811088a04309c606618834002220100026807c61302829201024a503254d20004c1041821cd2008c0000ad404047840ca101042050034203af08008491d16488a10180392b4049086628126e18006106211013415050c880640a31003192800515148485502122110ae091400340aac2006da000388c06944010b86180d827c401a020280440000788dd81400200a26734509103984212314113e220081903060bc014252800806c20c80999188410028094a2400c128b0e432501c280011021860a820462808e1c01180913029042e19220028122a382580022078210298002624067320c2b0410281148c0004104586c5ba84c24843051012282140019930c0a01544dc0024091dd49de7c1846d44),
      (61,14,4,3,0x1713e6940a59f23b,0x3429e384a4f591d588a700620a4a41093f54488c615bcd28bed06188b73534b203353d58a60f861300ab031804d634352310908881304ade002410142da028550de6ddc19906414d9c20a090025c334002d04ca0382c3b422f74c676586ec49fb0060b0fcb340a9a0d8b6f852aab13a4829ae8e3bc0e30243cd601716d0eb00a800204c584131099164e57a3853d9680865351af05c91e2a25881b8428094470f3ad92274180995871a1d9004c70021d0000443182e1b4d0760c480e7e53730510172080bb903b8e904d8a6948d54e0816c14088345230700102ca8d18281ca244acc4011440119a91229c0a0c58a9a04007062516088141b4083945894b28d904b8ee84ee808274045063653f3809183705b6c3a0c61100005c200719004dc2c7054c80c17224dae7c711480a10ec08d02a3c49d07ac5653080b4de50e2f539b44c846410d1902000a806b85b4740159e1206381ee38baca092e46aaa50fb68d82ca81669f8683006fc91bb0d3731977a216e1a0e129905a001661d200482821cd9413048c1ddb3d8550a02fa140412003da9064088848462561635900c606a806430b8328d5e56602696567688c305be8a59ed431889157e48c1292823007288d1c4d79290e3ca163713e6940a59f23a),
      (67,7,4,3,0x359c281ba27ebc653,0x442140892200010004e80c0a8c6601e8c032e500e20096b0e280d0007008010800988a8248194e4cb100280910008918000456820b48c1100576404cb227530d4a28008000415111200204080000215400024925c0cd35400dc80308c2822110036b9d064822e9593890022e4000010429a1000062080040200206930081024000019890060041801104030064000a092030de5580478001201f0200001402710e07a04d610500c00904c402000408600204400048040e0920800a901200408200c001c104000461000a1094120104000801480020084c41002280457200740b23d210383da3a42a012888015720004100000af852300e5000a64c14ab420041a6224ea24c021a459c8581d01001030a000528103239484c800086b870000a000030c0a1a00184020480c0a00080804028308a000c00079929042562a1910c4a100100002008a40700200a00208281430f990c5440608485827801b60052b1620b0122e0e88e6814909118c6a4c59241009139411496a29512380b0690d18341861920c20800000006213a20658540e24561031108100008202427901446b920028d111150c849c63690284b00c287aa01a119960e3b6600402471120044204004a8000c0200010104a024c084c040008422080a01002438c2864e86259810d224c687b904008150008021140084a003600008044240085e80299a74c1400a480020044803c00006c48ab4000e5e128004500462014014010404201100401818170a5c4708c2a020a4a63d7e45d81439ac),
      (71,37,4,3,0x1164729716b1d977f,0xc1ad103010008200000d0014471030005008002c4803208a4100a808053800001189000102c608c0000905082c20020265810c00001071469a1190251044440004080b125c000a0382010004c0c240000010004709408c070114139a40e8521404a0cf00480280400040011f40b40c9c300050081a095031894c14c40001815200186400c1032908208a810004048c10041b0a8f6082044082d402c02090000a000800a098443204a802088012028001a824103914449c01950802b21188305c94418440005c4e0432507444620505d00001048010300422501310100802821a957900045188020889000b21002812280e021cc28419928030040902a90058100100000a00b4801112c1040ea0929021c8b2021222504c100400c0110d0702145012511929062702b8a003003469142289300006544623810024024d110000818852c0000a040240064a008084282004c0106c21001369150d2c6400224004040a220006c384005952231880c30a90005e1899030020409028047012822800ced24890940e00c08328140000012909018028208915a985c0008c1410a03a8933a1014040091083151004a80d01840040440110087808010840431000f2612b44881106100844004094cc1b1355816900406580500baa28600c040432000820190058091284165cc06600854a0a483705010218106402100b10225800018a04180044028031e9700990105438820000080c482284351c280403246814921801200fc6422c30408088604a1430509ba0481040c041128105061390a000016705139098051821d8084a192290c102f002219314463001406950006cd562070524012430055944101100e0cc8490f7ee9b8d68e94e26880),
      (73,35,4,3,0x1eb22c742790b8d135f,0xae2c04c4848c80d1d419352934002c94ac980e882c8d0c2c4d045c00526964c9326964a011420519231262810a381738182994181ce8141888234330b104460c82864b259a4d26141100fce20078011cfc02c0c60b022440d06303a018691a8056258601708845e150a87a2110c8b71600102001a3b4568072909009094e016b42385001e0028710b4b20938870e11c904d04371a4080040963b09e00015d4bd2ba80007775440209241008abb9c08142d801b428103a5608131231232041a91088a520db04a511088083fc121e120ff040162301aa6065580c4682784c4f0003c8c879012114540e702a28848d004900bfff402480285308025c93a4010ca31600c190cc260c01a3b440103700ec08022dc26381490024a07190c3b4180b861d0182dc02a514c013200ca295104094560db06a29020ba6a262021011915973d8222a2204454441bdec1115110222a220de74d44c404202322b2e0204a2b06d83514810454a2980264019452a21da0c05c30e80c16e084c70292004940e321da20081b8076040116e2c018321984c1803462984012e49d2008651a0092017ffe80490050908a2a0738151442444f0989e00079190f20b1180d53032ac062340107f8243c241fe080084452906d825288844ac1026246246408352e040a16c00da14081deea88041248201157770000aea5e95d40003886e3481000812c761259049c438708e4826868470a003c0050e216b403948480484a700b516e2c002040034768b84422f0a8543d108864030d23500ac4b0c02e06305811220683181e01f9c400f00239f80441432592cd26930a088311046866162088c1c0b9c0c14ca0c0e740a2840a324624c50214602934b2649934b25001d10591a18589a08b80c9a949a00164a564c15c580989091901a3a814dd38bd86f472eca0),
      (79,28,4,3,0x130b409e755186fd2f37,0x104404308880120410099001092001805804060e2cc84244a9185221450010008a10049040a002b41322040241080c8014804f058c212049818c44114490e4ba2852402282021800800624401022298011020838008019459008125042c2010008c3000812519002201060480401875a011e0780c0904811b820000024160280c2118924900561265460422e82a454586044a20020c0940008042020234a480804081050960777a6000210100a48848a5c004013500000c4320f0000040810411203806d0040e200180810005881211024001841b014920000c14128700403000a00142000be015394420810975800101112e1418200200030945ca04022000280618a2084988690009da0c8b01c24b0c984b00080a20148a6d40f4251020240e54480c661211101310086051c88080148080085200431002028862097b802810a92214910808c020ca001a8acaa30a1200f04e98026020c115c820200c212209a8004400702058b88194110b03b8080387112a800000000640146d42114b0542440012a0400b2890010905a843885000a2285306c0540408a0214082408180233d841646929032000004982082014010016d08420501080135001220839001046215000098025e70090341080bb2280088080245740081318fc80400214c021700290c03408800a1020101030450190040c016430840018800070241101152640012d22a602b240090901c340b60c4040060b8e3400240a88088408d8006007860e50823d0041065010c3a1448080ca4080978442e880318c0c4165111006103010286b85938ae1a00d6119090c000d2856811985001726a4440210020401488310170403421023d60ec119014000042110620201a070120200811200850886908119747408824c0812044610e8a0a8100800083020270222c227246802201c041019e26d0911024d4060a0057003854c1c8a844164e080061078a5460420420a62000500c09043b38080911200100010000b58804809162c542e0132041b04a6a00930e876220400005401501010140c3709385094880520094982281189c53180c6cf4bf618aae7902d0c8),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x11022c7d88001102300001a1222b02001002a87254d21903102408008240840a8012a89884880508011004c50a5ccc040c220400480328e08101a40a8186000041065508104559820a020a190da2201209206040ac100e03120118001900c04210d020590a404227868800100a2831002084100318f0018002110870822218c116c21500a90200136949006742101c004050b0922162360051020200280d0b4900480088201c8360041000a002550c1a34040382080809488b162000608628d88605c09120d6000a080490a9904c90034030c30c805c00038000080621200025c4039ea210a8002198cc404522000e0a12098c40620c013200c048242032802051201a248021242100990844980056448020ca408054804020e02200ae00808690840416004082261010d1120801a2a5000405002a90380100e0924300c020a4904143886082010884ab490049e0004830620418001480160c3044644005514980101c2d240043804c0a548014004009890136002cd40505084822020446038017a41e92004a0020400008088ae1a8405202a6080820008514688482104248041401e814014002b340000014bd06ca2105420184102086824420a088d13451114042118146010428051c2460d006a2500a00828010a140170808c04ab8080e206885c082308011c820188a8000226110069808a0038032220851400c8a7cd0488004403a080032a104194481940004c2000ac300258405828819804048510840612601440b39d0c01800c250041b30285052000106b104714902262c00904110152188109c145901209c8500626048204e001416d0010a009b85802a01d42521480001007c144803019088070c10060081080000242c508d590802d8700040e40a73004809160102489020b60000020c09c380080081327160a0540001a034440830140002024804de0aa923004f140925804c2040084c61e00003b01100620604011910f0a3221200200080504502221212850424020a04a0548cc14208a4102bd812022840342e0042001417104c091294120003a8d44449802340c0004234250404c463000084c60000408a046808310e84cd124081034801850041941280c4210810088581908822482b44c8c841006500091c301368424024408408040515781c40602101000a78008ea3198010040445978c57f4ec8d015ce164),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x418082800a80120232448a0400d200120392080831325518a880200a4583e0105802a482003441200280c3821203448060510980001882464c48f013ba10008108a0145186828c02281a055500608311041221002803e40601200009c208802248014b06c120a144041000a520064800285c80480140820802ea058414043015c02063515190a94c800c20061b602892262440f20518899894000b0449510411030cd399000c101003604042ae08410b0040824224100c00614a42010a410202082010548922901a2180126209b0122319690114004122198244040a0c204216049860410014c20010a088013006543000063a2201e1285c00a50448c1801910ac5006004e028c81c880e45909304080040023864404401b10e69e10022034830220605090d3ac39390040042521a4a4209d41000462d000ad4005678140d4014481242c38c6e0e08400406801c20855259188000199e4408a2a402009458026800409115048a60384c104500c118c100b0489230c024000942244d411409040192a0d2a048408c821208302308100a252055a4525ca10165200010100d20202c1a58b209051c08000c083803e12401051824c08000c0063012852500887e1002025a80031a16640810045882c125005008422190c6800017900e43085d002901000004b42a2070644011307022a16900000404a005d08613804f40000b184c2210805005241a08d10040813342c6000ad2020043f08805250a4063001800081920c50401243e00e081800081c5048268d2c1a020258040400025340429d2512d50252280408620608242098810902a582a4c010481441591221480012018624890680418c41805104190e032890544481000b200d14802012a288113ccc00008c4d2550821c00b0100108383b18e1a12409140158140f350015a8005a31000415c821292c2521001004e4e1ae5848503022060960220043cb3846c01101130e20010008106484d138089c098a0390030051a844c00c1891052801d0a43c0222e300006153006400882840021940041030c903421021828101120cc22410014404b4c622406c8232400c22c04a24895040208202041284021294300180412212081006841083aa1010360040418004ce5986044104549106800148cc88c5027811232248a036c30021800994a84c545630201d406101410d02ba00820814009009d0a000930025280041011428241b069400922008821c80002403013e00a004224104460830055502c0a2018a0b0c51402884080042ee407891931208c0000c845030091602420e180a0024116002092a00d0403e0d12802008a8c552646080824e02400258010289126202400a800a080c100000000000000000000000),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x1501cf09421e019110030181144e080d4954012c401a05580d0510024b524024fc022070444863d081000b64418cce40030c1080046229ed34600002124420c6ae8000306114ec10c080002083244449c0ea854a8128e180d01f468382a48000013530820710a10001340885d27ea3c82c81a00000405030192489900284c06254b09600448c6840b00948d3b3d10802800247424a2141880540005100f4820a8002b223009c9262404811b02500114026904a20160e112b50272083440005544059349820800070401c20321c9e0444140928900256048b9824ac00901a3393661220001c0049511015c100994128051a0821308a0880184188c22e8000d46189872c0208b10041c08252c06804801c0900d8c150ab802a792ac809160001264101442020601618208054a6942a70b040dcc0104110980c4007a987141419802a0010c90406b13500120b930820a031941092144900222bc82007760100301224a71c00926420000ca442a00321846b0243c03006d4009444841114448898d490018a1c6c0e84321291010182188e1294410f80300128200a825ea045489240014cda380500e1400c60c8e004c2032e1b012482221072610c08221f0150441060e00821240005101e950414d220c004b54440c04028a9ac100cc40c260004cd4a2402012508c0248341854c82c1a000230e1603813023a300000502c880a0c4e228050d00930a118156780d0105805e914200308923038232a900001c1f140292004002db0280498802276a01042600e827205982287208c8005110550c31b1c108010c84d02059098400841c6c618550445000988270a20cd02720b803290402b722008c900a06da0010024a0147c1c00004aa620e0424886002144bd00d040580f3540c428648058500a2391828889a050000062e20640e03438620002c1a09950c160920188524020122959900032181198041aca8a010181115690018225941054bc0450001242080383041105407c220818432704022092406c3a60219003898318014380500e2d99400124895902bd20a8020a400600f84110a4388c20c04044a42610b81b1c28c004958c889114441091148015b00601e1206b10c26082a1129800021324801c72922406004037700209ea22004914248414c602820864e824004646b0104984002a00cc141478caf001180c844104019d8102872a14b29500820c34030202114041324000344809aa4f2b00ea85418d80481c00900b01252081c1004688201a70c8c3558000ba2188c10c0088288642082c500a414c8041d4044549001c0002243364e62c048012920ce8903520048a481411143c9c26021c01070000820c944d0115500011608272056a453834022904b20144005206c4090123249c806226a000a82097804500015008c1422921710000a00845e6e5894806810b189100348695230190a004c89a4c060501000002c09a09e2bb25d08816400042847020865640000092a0e0b17c0580c38b40a950ab81c911126082000001841b9443060000bab1821164200003165bca231000841840013998c11368004085e309110702201f92012569200450580d502c011a4015495808391440c0600444c03c214879c057eb628b476067981b8b451b5e),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x205000e2433091c0028100002a09484013e97c802129054080064942f4c4008cbd0a4980041102021089842191084040880a8100842094000a4108402054418e0088040801020110071824a4c18a10540840a821460c94e1031b152414002824a8d8c0864431102410200102090223088c0894310a02c9340508c29103c66ae8000490302480005d598e0200b08a992a5499510d004060004800c181cce060c004800090820808680402016101041097002c1918c204810c6260d003e010084130c100830c821008048a4023600004080001b100944d140b6008c1090831006d028b9440032000b0843400130008a00c2404901003c0080920243009c0040221001e0021100800e4000500088ea4025711000a00011108e30400000000831c42222040810044223c44220081020441b02008a08000414401036080947ac024062046024035e290d609834250084840290b0641ace1042e00501e780a0074208722b1211870204c8103862123510050034211180188842c00a000c004838800c00c004704800c0c0a2872900a2450094e14503316481202002001001012049a2088649e408a09051027926110d70058060a45028941806803ac00c20942000e70004290430003000c104428804508820c00300285151730030c00ce8a8a140880b1ec842103021084de3404476811038680240161c08816e23f20044190540a826088013f1040b3309103606c0890ccd02092720001400884400a0001392140006432652c34a64c260002a2007800065040829800078010c829888600896910061119413c000a94421200012108a54000858321a094811881290584c1a28008cc100104c820020cc4004086c2a301a28014580c543610843615180d1400a2c062a1b08500119820020990400419880082c190d04a408c409482c260d180015288424000242114a80016414c4430044b48803088ca09c400f0000ca0810530000f0020a000321932961a5326130001524e400028011088014000272402059984881b036044866681047e40088320a81504c110027e23b40881c3401200b0e0440b7110163d9084206042109bc680881428a8b980186006745450a0460018208851008a1104180060006104a100073800214821800ae00b00c148a05128300d0075844324f204504828813c9308862c9024040040020020240934460514394805122804a70a2819180090710018018008e090018002801a1088c00c442160050005624230e0409902070c4246a270821700280f3c05003a10439ac130684a010908052160c83584a3d601203102301201af14848360401141000082880206c11020408022111e22110040810222211c6080000000106388444000280044752012b8880050001380080442003c0042201001c8061202480801e004049012180288006400161086800260011468a05b0046084841880368145d148046c0000810000362012890080420986080418641080402e0058323184090218c4c1a007c841040434020100b0808208480009001830399c0c180090001010058454c952a4ca886802038cd5d000092060490000bab31e044a188501649a0284614881c88622048204002041204461110818d8a920a001412546c6043949831420a8108150428c1929a0c70044020400810088038c1150201084128001482108040a80881010844c210c8842020440000c9285e98801197a149300081504a42009f4be40109482a040040a001c4866123800502001391b7f0d30552a832c3fb6272),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x8289004847021871804140210ce00ec0e1000810c81017008428c6884503286e00091900080820d4282054d000de8100200842202152a1049514110407a2040100501460c0b09100052440345648a380300110288636204200a128fb3004c004021110710802022a02a5809081c1230a8400880400848119044ea30210491101920800900401ac0a34566010618080110009921c085002cd08cb1180495c080cb004406052084070604e07ca0205080201012204886440020241c005022824d18b0640d5c5850a80907000021003040040038c1400084276483c8404c6028466314800412060015810228208301412800008b985f202804210c00921c1809010f4c09900062e52009240a80382210422428808cb0a0010800b44f01244a0800042058088ecea00810060088101022828c1612c23d0805410118122c380610a410185014808104b115882402058450a6001c064ec41044010042a288d8034001254009550c60204082002090c6080812ac00816235140401c9012022006082c90a17281d1258c0881160846400b04000034900ad11150114211804442420c1c040409c294c80030109500102008120a8a0d6052a9300a221d081250490c8404040710882010501c0086401a14140589a02049a0182145c22243009421008320040440042062a5a009baa6da901280318c0052003020108600ac40a010248100d02a886820c041310000c84e001482c71420c3490022201406f4130600833010fb2044420108602000b0221004049024404022c8586f80408880013c004852082583206989a41030642a682a220010240081120809223a8e0200214580622002342800ca4083280302ac84c50408200100af006c0c4c048442a0111a01802309408104a45824400280109a22738208711049a021124800420108b04d098129a01670220224a0b10a015000041c080001d0001c12765230212d8400695410c810414026080171c88885380a0003041910200320800e341404800421206e849082222c004120509e024288c08a40110801648b0a800983002d10001a00215269208126008e8620592401802e8c400046400053ca0171090e19405022c048010110c80108aef084a0008300a80180008598430080e451090909134084e00000768818aa92842000122488782150001280108061d884a2812103001d320160a812012200298a0408826221868044752210228001080704c9222234042c240951084009041b8090615b8184a0104402c440520c0404480400a3009900895008a060b740f40102440c544d0a81080040a806021249468001608c03109012257b1040851401042001b08802400f062208b2001030a2a2240180b55924002800440d00d4ac14514cc3000106c0020501c0680600a0005203209e4849820148340080447890026620210a2500204b38290608501a1001103424087a0010018d2102280a80d8a02fc8c090e048102c200100108c005a2f984182800e04042008d84102504e10201110741804050580210a5547040010329006388c001801200d1204a0a8c2220c010202382018e10a2eb0100814700800040c843d483612014008c240600208a107d2000a30e610c0114b229082000c106890104366120300050094120c44146c7a88c20640000388488420106a010304004200c90ca4054e426a0204210ce95420410342008004200286251006c00222786419080358902068248590400248467a91001a28402c08280108204f1042e0401108802129e091800212846488012101c408234808b01c002846c88348885001185002061a92a00204600a8180c14c69c7f16eea4269bda889701c68),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0xa50498c1c0510100d4a88004402b000a000040c0402087c4038ec028a0e1880840201a10250121a6830500989000443485a051c0410801510033008021282104631348823b49013000022a480096090128c40c0440100874f10182c40001052110000042a200432b8664440010a23060800464a001f8621291281d0e8849404105a0001110828205208802e0420d0843919100e820090104614b0004a31300621c08d23c80100e0c0420002404c88000904910d60610c2150019386a00400111053007400c06519085a8204d36a0401014244040a1013004d1200c02c208870444061004a0000808961b0442855040215080505300200040ae91e041cc02016008a608c27010304a302402008200ec0042190274820164840900e28416020008494b030a0150002008ba481603c11082224c4800034020e348c117017010010030125d5a0580128c04282100013008024122618208986c070124400400010049348023a02e0295060c0185468730447400840110000c41d0516888006208208c2010e1403021108a20001661400e482a0b410a2098c004082126000c242e82423240003210230420906418688821412e48046148c400720a0001064446c000248704c215040851184068140408305060404cd6402ea226408c22504a010120030200060a3282930006500a102701288880900824012f12051200a96032408002003670181292502b00889c08100d2100a40c71d092000050100884187e41001302c0862402a00530c24000225480c427a1008b00e1420a00209049424038480b2348200166042818f8010400848a980208168504004a4c210810568838595020288420410000072880088840c60e810102600b4a21552182200180008c2241c2904c42700a8024040c53819009158000a116e04288a000c819200020b3529010014170245013108500029118440201200590106102299b02800e11632498000b880008a8180150e3c4009148000222204147040042070870406b0012ca00a480a548008400806608a1c2ba0404046920000510204d119d124102a008cd12014408005830d0b2100128140431405420402a31402a201101a304e424802210a0804e800000d30286184d4c0480206002a8fc2b29110910080021840411020022204008d128102cc2748201809419a1890c0e030040a4100511850240920a20145c00826a0c000340400264808a300060511c68115840160c00784c860028512000186110204008c032055438089418000282e002014bb0219a88840146014c418620880041c401600a672059040600262200880246102c20100529040800c2c80024ac2c14600a14020243013e108081490640202d1280090b5881002808c0003008c453411612084224453080012040406e7052240014544381c130a1230b00028010022a44500b1240400854211191802c168000f934a1010432210c0280200e0802a804101b006c80000d02c9c0d6820102080415404916040295320245035838310005080008b404190a50102920290c820040047c8000216204658600482001d90390007460a024ac02419022c00c403a110a0092038462838008960000912430240454011da20461030270808e0241150c01616420100088200c0a50abe0404409820a02040090920180818270a6200aaa4642120a0a00a889290241100908ce4c02802d022400a0cb00014104000102029810a014203a962e40020865492a0840a46290048480200020814b20810411c748c80c000c8c440881b01c044c80032084822c20294b420021091188200c0200180c944031c09e0a5300002030020003a4270408a310836806640090890410115070923949000a08b00c2004270854204ca44009000300045c4601500648c82705029e80b8000202aa4480080146404904e80204e944300800144d00010312001500948d86328110641d819201000c0ea42e00888000427816ea9821633397be6a897e1a),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x4ede8004000831c019028c4482290600ba0648c091114484d888004040268e41b5a302580800062422015b244424406556058002009a00024c4084e8c8c014b526080062381c005c8904c02a0ba0a0020c810114404842942c082b5021822ca502612a814e018300890414448442c120c241001a1682303ca46001eb912480022c24c4000e001468120117441431812e00829a220809c8800810412b908a0c28d48600858a960d41014001f02018305042021010b8051154a0ce0d400883445944205a8440ec00400023a0470d01090301d048440f4136024881040c01038643840694b0b00c012c2b2008a16c0000030451b40e1240b481482a026309a060000594c12280000a018d80d015c923c0128a51144030a1054cc0020460b10c600523920308061878190a4028142a114112a221020a982a0a45400a8c549010804e50111a308a00500a290403090221a081452ad412401a0000108fa410a959c61a02040066008264903c381023f0408050194280003a4000d2d01b4b21028024a84ec040c800123260d4a102001258b3968101108c5c03a080020c6010610002209080e764d90194a0c05120280c20dca01241042c8103a806c210230794d0840001c044a1100055304c628e018620512001519048109b2218380c4007c01262a10f16502800720411000cc0704200402238c5981a1220a3901c4c419410119847020205238022041206a882250481066d3140033281445504054420e000e28e00502102cc84004952ac0441888221608290e103082081c10a096a45901012c8c236800cc430801100bd012a52151a080200c81248c450520400c12810604f4ca80001413ac204c8010913981862c4046100e3014b056001c04201800b201234ea026c70241a14002a1180809c92088aa210020900492122b181a84d0240098a5301806908147239010418b40c083664008090109040f2a2084847311d042420584c200007585a4e29000c64096c001004048a3d058c20d82c100000b2021e0214203c20268000041a0d8218d05e28901004001b481318004a392d0d700002190d0212105c4671090822a781048404808013360818168c10404e2714084b00c06528c80120590ac0c6a242490048200422a888249c8080c42a00142c12071b202b9624026800c02101c0035069406380431011a30c0ce44840099021ae4140000a997903040a4180102505118924098020082c54252a405e80440086119800b62189a40404d12b482841c08208604384a083422088c1101aa549001099a042050038a3800382115010551140a66001465b30409052208ab024102200e2502020710cc40414c1191c04e282242c0cd18e2201002107019800441027000a05347842a32401f001180e0c226c840904c54002450230c038a31906550004429101c000108594f0620421b00ae0409a104124029d82180a0245018294c04d9373808482200043040318200082e01d18844040b4e68d240020429583262400098101b90a9200a042696c05a580012e0000a14c05008107e2040e1e04932080330010202c31cd4a8412f88400002c012415aa514082c2204860104a28050028862c4405390084049518a80151282a0ca8204222a441442a140a01284c0f0c30086024e250031846831020019950428601144528a401e249d40580d8c0280000a24194d0000302c863202a09409681243816c5106000001b4288026a1a4018068694b010e130e0401810408920364178110905c0604840587102e20001001b8110ad02114d116088015839829544500e8404202105060c0207c00140415834a8d08030958a182884ea4104080089c808222ca0803a40c614117440240b1400380011921a20009244ebc003129e0620b42c0041218241a110911410488060c03940aa4320529a20c2056a081a14a1090114404098200282e82a0190489d001c0e23000832569401898b90811920002c802000d03553011211126d4022123000080d2062d6c138b2010100088d909144448189302e80304a209118a04c01c608001000bdb90000000000000000000000000000),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x200122845c2a2b40008a00631862289000000612310040e5681b10b100b401450803640650220108d0841811018402a088a2000a780c123d9213311100540410c000189640098400a19c402024404c030288165080501344200105c4981050825a3202252004040225aa40029118212b8902202880522a0220b280315061450c12841414040e0608a0c44002485210c480b021000104830b322a1980408281102d0562420018a09842d10009200005c54008611c082b4c80824e000c14c84210208a24286501904c0100e2600044c1d8402a2522309044102208480a402018326f0208110804214200460b2132d14031242012382211012808cc10b1188120812005430542043c90001e0606e401e00613204284c0844000608259c0d816045008200228208881410044180483406902293c2032240a20004530e4101b200034a80b20404da020c02100110a0624021b44806860a08d5442043848f00260800809c4040200a10c1a800200226dc2c05044fdc3080008c09600040000d5802108106152022021c02641e188408003525108482019300130d80900058482c14a8a048001723070880540122a824458902805f230010012101621840060400e003830a3a844000c211150a208844814019941501081a0062c21082862980cc01028723401234020082401002f80910c0c3240120286901d0238180e060000080d2a50044ce3220c090810412410812a86180000444ab400e440941810800310c6411e002420a02a7350c28007508080500414b00240210478046a00438002b061409e8000650540216700245202424408810e0080c20013ea6100009140497004002062482f8020412834608053242100c0144a5a0002c7202c0320033000000068c6360152682400851488c04c8393810108c01608080212436510a0308140201a2c80820404b80272a02210a502e051002b00410b00d203b8010164e44240100240140510901040a464eac90002311083274040006000102021b28e816284460644b900b460ac90051002080002c40248e15545409401000002898610068b01b0c11140a082840030652000300e810024a0d00ee41a020202c13b80582920040b806000252060010a08281444186c068b00430c8a00000401481515543892011a04008200450049a8316804e91303110a340b8a6c20204000300010172608446200049ab93128104048450140120040121139340400ee025806841006a004503a052842202a7200c901020809a2c0201408602845361242008083401884040e4e0990188945080120b254036318b000000066002601a0271a0002d291401804232650083160a410200fa0923020000074901448000432be40021808038408811212025120073420150530400bc814306a000e1002b100f10400120069410050080857000a185672a028212003c4131846000840c1481138016a91100000c30aa408412410408481822639910052a5808002030380c0e205c04b0a024012618084480fa004012080201624016270a0401980ca30a08421a3002c08405414cc014091088228544421800130ae2860e003801030010c234042400400627d00a048d1120aa2401500887062740009028a941a090d000080d8640064c020908452560008128c3c13201c20220254304084200c580001000348188000861df910509a1db22002000ac184280201011c80800832007890e1021155882830900916c20123028440042018202d90102680a9600026c041386510002a81226021e4a204b0160900c1100014088820a2002080510340d81cd20830001108190a102643003c013b0303c00049e1021506150024082488c468419880a4044220e240212420145a642683100214210084408227b260c0201280908220411048622522a010dc19100032380401904c0530a122882042109941800392080996a081c43080151d00002480045810c828c002123505a0440a08100dc2a266860904000420680918425012001118288303810141410a4185543054600a682202a25008a022048ea420c44a0012ad2201010025220262d2085040c91d0400211640500053408a06019011202011cc28010c801348c00018410150044466424fe24180f2800228882a010c0440c00858840220530136008514016804e846c0b5381004624300000048a230c63002880016a2a1d10a2400201a75e89ae2121f33e1211d645eb96),
      (127,45,3,2,0x172a099c419697f17016967dc66fab17,0x840208dea872c0030a00104088849082c032000400c059546460350c70802000109aac1a10016280034841821034089c5a080f04028880380a8070001341110006861080208098151053cc86004099400102c9644c50a146018002891424609444c02e15348880010000d5060005a3f0116620400ad500100086c840c080844c978310900061053c188200004822808880944896a928600a0400480061e0880814b0284324402448e81082121b08080a0001a0045043343090d813084e012210418a2420c421a0811754100212060110901050002cdc811b05104048e202b66200c2a0800a12a5480e0110c0500055800101341e2c201800284471112008c044c601a08608100a0963020313060092f841b56007010041000820160320107100100c610610e8066c91c280440000406240084110186041144e41ae403420c0a2880f8b006404185800410284580808602b3045802442108704b290200400304029438440531229084880f31001c802c4208028a144828030192a100586b0d448001a8283500020229050786002042100908bc8cc049004025092040b450824041b2800c61a1020440ec4a008100181a2c1088180190008202e5251527101b8a09880401004a001386890a304671c9c24002a5004c480680008c40104003800301249004301d100331943340411b14000022108090f9081d48650042050801100080bb00c44581c18a0025a4450221030da1680034402c096804a01041a2841524011e880611400010980e0204904d54010214711148a00178201008314800400140a1095b80a049021a44320150b0a282180a8523401081c0100540a00228cd88206241dc042d000108103001800948c182a0840b22b090003c817001090a5808b82444025a440888208300850a04ca440400855c04720081cb00181814104486303a941009b1a000018184200c0340a844d27823091420004180d06a1801002a11000130a00cc1b9010c082072090200c6130056a929080110581a430842a4000288031330740111c0270422004529004a0c22204c04409b01b218c8a001038100881402b00d50180b0450053101242208009c44aa44a051104c89b11c09888800020c022848441181c209004090002498060c750485072880126420000c63cf430480b200140000cf300c006100818016f2c482200503401b40024181042005408caaa040650814da0800140214604522b08c24881c8820a09c000241000a080885b2a493080496d0922014540c6a04b6060803202810808500c4a00cc20601083b005249152801c1d21504b70041000202c4c11008018485010122128c200c02ac448a010128c8000adc08000078281a498438288100d0b00c8b605041144801161044010061d812be5813000a888200e0c81004802400be30058120904284424418018904604190848a001a900a0224000474da2085808704a80008100d6a827600100f20312990804062900258a71440936400080020c614042e091320064092828840450100b4484c8100111049020a1017e40425509c831c230080068080004382148c08090c920325111108aa10204019015204002410e16898000d04292482a580a008da3b04022001820800310a24c0902c0406180116228d000481928d41080d41c8203990045806404e80401c0004cc802403609304038c23022500a440a2a0040eca8000c0668d051404084201484128604120108052140040449091d055962080023c20222c130c0500142ac6400ca360100e8400028c6409c85809601108108000308e3084c11602060474024129305aa914281800810002c022788c0411008c8b9004c0a9250443010a832800048800251e00b3002111928911905400461c801c00130a380b21040140500a5448c4870068451002112420800055385604ab006028070808d120044401810f104ab08aa80485880228558400008022944510096c4234000292800a6e48101802c04201002bf010826024480e08022c1b280400c8a3724826180240000d09409a0230a4409c048180c280a08414325c0600146908782c01a8c44108080a8044230ad0000804000121086325a059284273d02120604082810190c4120a29044a224380809e5400d100c80010e03810c152401c8504266800029888540a10022c02a4942062006428f18584008002418801031a808192723080926100c8480c000480568022680880890580c0850e40e50524069450303700861484840c0a000901020400022202522410318229173d8500e00690a8890086108800a863061410f8188200615a8013058100402030896810c34102682000000d814055055382a24180041120018428c22d0148003d38f2f822858200216010008c003c80001a0401f025108c858e204071020a080094530282226320148010a188420009938ce0080010953098543000804424c34234622c020280318202401b834201211267211411b22020428098202834c800240206158a282220c30838020004c20ca2804005445012585a44080003091405dc38a410e042001129310027014c42010742001021a58081982409404820c601d003102a2d0104c820870d08c82340001b080212810201245a0011d1390028a615003510629192810c59500201001a0080000048c0804802820eb1332800458f840132229080924260104c050862028748460410c02181b44010404b01754009000a20864f15802e00220200095402cc84021230000c100a2892045a12247e060450080da40c51c08110090010b10b880000000000000000000000000000000),
      (131,101,3,2,0x22a273a784a132c03fcb37ade1a31babb,0x900a1200132826022310100050f05080918d0000834c0a09a5010008900e994e0c30100403460809740c014c00881009882160904ea22c0901202c108b0000000a008d2910200004890188a0900cd020249210813846411009960a0c8061089b04028003b040560209080900110226098218a0140c91822b961022082820026a00c90ed01090001818a48204401200894c08e808184241a8014b8d93051468620000044a2426b008045c1250000421c0808428041a808354880020180404024c32808a80841485082000ac921219322088060080404151d0080f16101000a1d21b2062010484002203d1198e0100390010a11408050849000810594c8001041800c0124355814a01002008447894445a0c280c820c58488130007009818ad6825440581601030e06610e83104154040e04208320622203200661204110524101805a043802802140400210281b3090805c08020414c8882a03105a90318810c304ac50a000008a26c9411916890900279603004020034c0199008250428122c620500139008c50829f060000383040a401002242c109a011b21454043838604b480001204bb20840848ab411040a11806150900200a00932808080e28c0002002b11051a0480320842024a2044058b072020812c9444c8405809052aa0117b02160908844801228a1083008302067316180901c2061284c64010061248220a5a188840c19a21429020110a2228db804088c068a8901000228002005404400405058050882d00ce982200800c2000482012a28021022168035d0008c06401129c202402b800090e10c22a020008484102421100a200240461565401cf223424c0080408e88080014a503d400060b021441a11c0a0405380420098880481400c0b440000150480940c098c506880bd43201406203000a00278e780801114000182864483c43001a53002000304400b798c344d8004820243840021a8022801602003000100920081ac910343900c4480a1100d401a6000408c1800008db41811401030804021620344b00082a840c018860141b0ef288001421215680410105804403a201f0301000402010a02431410dc1200e0000044022021600040d000bb0a80eb0842a8483104d681040048c448224544490622ac9001918a00220280b091468017005000047214094c08d2184081086001c5411220108244009581a0c500181300410b00210d8110d53282410044d022c202802c800e0454040232a80422089630400002100888f250928c551490600004e1466808086ac6a00103224a32600b021006580d04141095700080201803006a0c500200800544480018c8084295244b8120808080308064e8048803088900042021d1420b00428084404463a22840049a20080841081410100e2501a4a54002224401c048068401108005180910a09a82801032810400b08f00b0844aa0282021224400100666045008140404881800054534046088182009801120045a082a118612b033a81c0890242405084530cc0260480cb0e114122d03048442c0108aec002863c080350a01042005025b03c350d8204a01480404067480220540443129114ac037408084012c00d1204881cd59210000c646419e854041202a409c0514208c000a280c960420c000e3500344879202123082c86472a426008000213020290840000469e12309014c42008048280000960448f42204398200c4512291060092c08391410002e1118050882d21804408900109001164c110e25c7c621000c0019200089a140c80808611c41200d00d68adc2100831101112a30004c00082130495c04812810420a10828b0640018a1c025428802080850010000c02002021316e42610656a300a911ae0d814c0630284c01021b8600400230528000434ec0aa00ac003080290400a0305f04002832c01040c5103050128110e34400e9c000956cb90001c12471001008cca1c098084050140010cc5320389c2007500088401d8405c02041693014bc0320a8c018481c3c72006400900408002b20001c2e20a3888821015010e922b5000080b20184110890100b8024108f25000a040140d4090100a64b0023100140810bb8978001919081a01096804d40902505a80563600046222010a3a4ca0084014000221146c0520050e2001f20002036308048e310a1c062000a128000f08d4528e003a2211a607d01810868000c8028108a246137a3890e4c0201424451125001a0504010800a2263c130d300102840000a1061024100a803302c000400c2800e24621130481220054850721211dc020404020a8100004e08421021000441a08410001f1326103002100590b54082ca00937a1198010189a10009a101420c0081a84817946404702410494440a0000c08409182c31a018000a4140019024784ae80a88243a508088850088c080008c2c139348040204470009410790308a20124210880012c0c08103104188171090008402a14c52401040416c008082302190985c0a40016412c2a0871605441100000c4f009a423027002c3320060c0117404121080f18c0008200a0408e90c40782258080000924010203142410a5d0650100000200012860186620a2c02182d1054cca4805010c1488118009090da0414488e03e0410040a04305d006884a10c00e0805b180810216540002081104bc2004c266000208148400c89123bd905060029a18090701a0541828409805ad00307090521c08a00001a249051194221860c1008002282c0012184499484a0080840099d142021444318b8384418140908810400144040447c90812402d9004800a2c930008c4100240851c0113601dcb1d1a48004205091c0001282210003c010000a60095c070844a0008b6564c04890c50e8264a09e91402480800001340523180d4214c94008610825048203414a9412c000d062046bc122000041204420290c0c5c140034c4900502d210046402c0065800000000000000000000000000000000),
      (137,20,3,2,0x1a74fc92abc21827733b90610f5524fcb97,0xb18042534204814091e05146a1418416002091ea500884890e63448900a41800ce027828210042080d1c3c800002880900086a0a03881860759104620810b00410386a00884280f11c002028005c1002960c01001803ad7001100100422024012090001460582841070c898086213000950013d01b2b811b02112001d03280500d008546f04a6204821e1100112454c81420288411a59c02a8001018ac0190001760ca542800018001108220015684a0a8468602803c220f14026c120003591445c20020c0400000c80a0409b800803c42548614840080100102200406b281100420c885401492b8d000b28723a04110e80503212dc3014045400401073281e0c0516881006049880a2ad448234b12000cd5245343174e048050a120000641022070980300572060480080e249a4ac44163220220020008980542e0a100e7e9a1206122a0028224888523114000050e0000000c5c524172001800d200850e1220800840810e01a0103200002ec4712043b809910060f3804210141140024542448102884009420220c69000800014450406c24047601080021a2154822843514500090025403065368043c5000201000815404810646100508441a26d48410401010034080404429d008a20140e19222e0688004012296301a8646a2004c02004844612484890042014202900341019840481d980004480141804b96d62140aa400480888300044424a8002ad8186000890436022668cd1830024288278086105010284228038002422094c0a0c024400a01412194664186044144014a4d44950206100a84140558344420340083508102004042a000507a020960a20c6769080d008e12820210002b224410300010c0c252a5a301a1a08a630180002b0aaa20b210d2000e44831722100e145c04009045446401a3aae001a0e080000118812b041010100441016848ec088280020660c45200c08000804186901164052e00c743002000502008146100803a04408400880213410c800011420830b3884050510802e2a14120a08080011f142e87e0410301804b000681858402800960201204015c2100c00264204844002089060446030429885100d0024d00020016c92000502214062d124800081a8a0000806404044204a20608408442ae9023b204cc0fec080040103080444618890112840b4cc2ce24400802b800088041c0302b1e300e0020424088090044c00a080b008040088030084c44a2061a24009180022a04002014091781c8002544144c100c084224a880402062020144881028c001c2880c110923c02d0580042000004720da438101b7200f181a2202040008690000302010a3a034c4328840581080800009090200049806040720c104128c109040a0812113a10238400003a2237b03380540829804a0041822f4da788a02008c043222084c16420e8c4e446094c6a000000258a01c02200410023238b001e00a0004042421841a8360300228023c001a032986261cc600a0036520030ba505301e14c0588140800324451d07014204264807b0600408a4552018042301380003580800012601018810c614804000033600840181011600591120099a724c2d8d0c20d88502040e00c40422204c0190222101180381020508d821858da19262cc802444d00344040c01080366000010094318408c040324000080d60000e4062104c02551288100306f00932102140705c5112600081408d01943c065052e8600253600280319c3230ca602c001e200a20060360a410c2121010002803c0068e2620041002241c028d20000002b19483113918b821341908222610188020288f2d97a20c1002900ca081500e606f6222e000010e2042e442400281048418a41041827010300c9000204848000080840d0108a6119602e284020600204b08001020222c0c780276c040e12d82610000021000d05a01e248441808a1c0018a0408914020230201008a9221081804191411520009c0f448140200102a2000c480122c302291190806008801008068082801910048088121020038063c6a0601c10088008ea008011239a1996810a440488c31110086040100081bf8199026e204baa11081081022902110101300800028ac080009245a30142205000249b4002000592005804508ca106031103048820011090213200180421d40102402034800a010d0c0b0006900c0624103f0ba147c40008082824142a3a00844050108e68608214400009841642008801081102e008043140802050002006171803a50134404b0c10080008180251183302000a0881b890b404110040404106a408c4000108382c003aae2c01311510480101d143804227460913800258426822aa86a0000c0632882c2c062d2a521818400060411226a00042020a4388058084b7318228348202f040002a101002040856080160211160d501490a8043020549159294011411030c133148241402801120182819482212000e00a212a0405043080f208a120060c598b322036004880030c0daa000a9211100060888090092a814235b4e900c1400910000cdc090108c0416004a0214021004890924311090022190022b130ac0634a24010008b03a224c28140228805ca1101008160040401041095b22c1108500431304090154080040200055e100b6530601520048005145610a2095402c20008403710121b010511400008004b1822021480108a04091215120014414042180e7830044c80ee1024711ba0000260402803840810800822438508025800c002741251d1800000038500001446250889220a012a2430242cbf3804283a1500c880020022022634111a92c92380800903027500600c870220413000024285009039746165125598002469620915aa2808c90300408b450183c0a67040100151014061da4260500b844102e270a680058ea49401508982100440a2b01002204004008010943095211e00800ec810280980000101820021d1144d6000251b201478221e00a030b10a8290b5400220044000c0000a152983740004c01a8c04004aa01cd2c4108a02140995124400443c2090232907b15080580500a605c00244206c40ea6c05e400548006423080c89870410a0503140004824012022100400440075ae00c00401834a0041d000a02001c4780a108822b0e0410068408231044d7030c08e0282a08004808a000009e1c58082100420a0f20b9800c128048916338489088052bc482003410c142b14503c481409021652100c6801a74fc92abc21827733b90610f5524fcb96),
      (139,84,3,2,0x30ab7730c190a4be0af82daf67cf3112af3,0xd28001004804ca41020c419000400a200570070284414441c604c061a0c02198d06331404262084688c4ea9c048e0478c0088608817810014500860a800e4804900000a020280850121a226c0020000800200063c1141540e9125000168340084212000004a08800820204403a00128012a101010821200551935480a200a651922460c98122cc122012a06c0280511090200212000da004c0c1010072131b0c00840917a102342002261810ab546004a8052012108440100854812440004904d630880804184209c651802b8c080f4c5144000850d140c81021044090ac10000805dd90501004102390a08568834cb140284111010758c02a0802e90461e62542005ba0010080805451150842029800040a480c10120001084223d40a5e008802125830d7aad40030b2311040324146019ac5101ca32b140442a12280909620a408370a6828230a1a42090008220902ea3890002000306108003124be7508fc05000f070a21c5800000b48002d099183010922340a700d0c3042da08440210e8ba84018a8a84208e3e14000088057205010042003d3890c12401a8180101000032080029485808014104111025004201120c1a27e11a04a12220c12432411a0300901d28a10910230471bc0010181dce309610082ca4841200600010084083820342000628125820040818f002a0400d0d140022010100649e0d060000008c200a80180311040280082a18600800809023d048214012482800016691810fc12c1864088018528430a42c4002b8310578210154054a00ca906a540090898084042c03320051681020021480042020a0022003084010600681304810404d0c10302f1011802a000016d0440402010180014b2012840000e821014482006281840008d0400010100c0b090880048c02c118550308080e282938106202ac81094c12e0119804667102b0040b245140831c112828b9a286021080002114090a720c22a800002028241204809800c040500b02882c42800210825400e8a0113005b2c8111182009c858183622c0902813002400a008104181050c0420c210a081ce0a940c900004402898080010900044280040001088020a0b6601d08062830001a044004028048c0b00008022b0000a0e68920c463005509615008d5222a1200b60406c12000000218434001104c400f4958804026a15092c420091402140a070882f140ccd8180240802c4080210428023412004e003051268909420908400040880084304009050610389080e3c41e510a201c3a180004c04f000090c09c1000090000c9004834220849c8440036608019020180014008807068804901312f11035a4144048125a8800e414086c140861524c018c00190100400000888c095e000332020042109140a001da43ba03ee100c001b019818e1ec80980089646003a1782410021c080c40102c6653365219488d1c0e1e464000e0f021000fc924428660d4200016038b292000279141e0415903c270a4000004842904236600b42003880102808200120290e04284418082a001082000841038121122818040045600a000881a04410800c357810111040404280080112001c0c070044cd320000000a04460000d0102010356402308026888c2a0a022324a0b0682f8ac25401800205281228210060160008240682000cc8ddb441494010a20f20880834c1011147051091008024141408234481000180420059022208207500669c35e03a40530a490009990803191000322488f51308983c0054cc20011618822e0c440f05712334b0400070c840012528d021cc1281754892205a10450d0184092004f25c58a025841264b49208042554040010488048208240002700d00c64024540a0110013844815006320802840100808040148c0002002020285001b400558c90502a018030000a4888080900088b204d20821000644020015c0d00040230228062851048c1110aec2408a30068188430a2840468f02400890a000000580228410810ac10c4178010414191d102177430160cc98001119988009545215a3081684a83a3a401a044244202a00153400202021ae001884100090140b6a04060c1006c1008e521025d78424d200105d6122823825d041a005da0806510080d801920200408071004330c40202024024150681082d01a320b0a3802110070e30b1430140104056115600000e01088a100031821410000508847590b4c4549192d2522a012083a264404c48500001006654eac5e81804a0cb20086ccac190613449850104111810944021340c049a68902016807812784013e400400503c888080388c40484090000dc0035001548228811000155404a313f05d4c903601b21460b427c0158a2012108402285481242d404454c0210e006840040008010401100184a80106000c0004200121c2941403a8124ca048d12c09048804ca49806e6810914800ca883013a520026024d1798a8804d050132038c9680892a101216243cca1e000020004914b2c0100d51b512c001804332de0027798ccaa33956840e218240900008080002110201060000018a188c05000222544786010240391018318911200040004a089010329840301a026d880218c5c8cd6004443045448a8a600444802360d1b5aa10a030120f8f8d03010808a80d2c149c00d10801403640305c84003203882832801908b2715950512890140100144403200c21201004c240201008414001121168990248002021031095540e523020108640e6a360180c0d00a470602c23a8500900284a88c0401e0731e12a0009a110acc8500006404081c2c00010080309204010043020861108226449000205014024206196300041440e040028010622040a26dd9812400b00e080814014d03690841612010614051310000011e52088011084403004020006003840383011008a6c0001458488042081802a180440080c004360508881818c86105091870468288486400a493914a060021070940021348009504000800098ca1a02226410008204d40803010204020488d042302884a8c30eb1c4105249201085384000011c0845982000001104109245c0211901360910b0a9024518a06249860c11115182042202016f84a4045004900011084000440eb401d080a002b20344316942c90951100044c0058840001101120820100875b80050603496131a000015480d2c0e014121197c4c45e109484045290ae02405ac0920013a0f04a8228384104c8bc112003047420255138285a152290b0b10810128448a15a0003c053000884098008700002001080c301948e2300104c1c90000610000120a00206c11c6a152132109000188349940848a2caca06100000000000000000000000000000000000),
      (149,59,3,2,0x13d036bbd749d181671239a062e4baf75b02f3,0xc00f28020126832050e9806494604ca0c2901480080020800120010f8104844cc2e01c021018a0800812520000500230402e812142230011147803b00a82844552ad04920301280d1000a82dc022010440ac02e52ba78305a00024204360d04c0026bc100402003045ad813520192858c3287010a408828059244a6344581b500280515206220100000926b000010003001d20118c6404c167000185009d9c42108088001c1f5a12440408010708402210c6a0062020055004210051100401819480000b000a820d21a044d000825c0835a400030402000230111c18000061000314800ab840000401064906c40440608820408540886000021152468b5000044600002840041083024d026a12061c008000884100018190f093c34000c5c630290038044c0c5908028240108844a082598094f849033186007889301106169102009203884020311810804024088003086c60228050c048207a70d14415c010842f050018141d50544391b08806110400a18992642021a6200245200080002824a0618042d8005179001b89142586c4580a0000100241095e4a400c9102410048028c10820062100407c84028c6a0a8bd424009004127503813031000a4220290840022a0b5c988502e008c030784603a9055a1204022411004484077a1e18640d21098a3034198082a00800180007001600801186283801c412207e034b40110c4d103020148098524c492a40809841a28980250090b488421d06930522240848d41d34a949040208e88410c030a14025802308647a8281a2246020694180b814840004040622420020144800c20842a8093a8c874a60081c216b298012058430489308120100044020c1809001c8016e6210208811003043a0239450151a1e20206801a20db500100060c015500410008b2600d4822326064a25ec818a8021244102b08e081484db14202448888d931d20000c004050440a24814063270004104840484d220a109401825c068842704444204d710401508c91070b0202840000114a0108200087010882460512211002281475000008190a0100284489044a0040566412b00b80021c15156c28c02640060188040421010104c1048442042d01a9100224ac0084830d0300220304000110100846a012c444210052c465a75410903806281881412600c6ba011c83602d46404064420502d1224c004042920201c1a0223044b010d2bce600c00220400405440118804000926414065941020a022ec008508aa180a85c436328080c27000681064831400c5200025500110a8a00810400005140410348e0a0202019400109843800881a880211805403241400601121108030404015d305002103c7480001050514e4196205819c82ae9210970a821820880c0483252410018c880601004006510104102a5d7028081010004806110320410114141c00008040a0e0800e509489004828540210232a31c00000600094010019234107200c10d880080084008024020101a1348000400981a3804480003500308304082120089390040208048908480000c628000142ad80259323b828a0020880b0095170928010d41270004108000306462014044091080cc10c2000010c680c9d7920c911212c1c6020022640a5043200464ea003d18ca044cc1008f42510082400090041522523520801e0c000810a201002018118a804001c40460809e000804c108920008f059340049092b4888090280394400a7402f1150800100b26b08860897003142a1580c05aa00294388e2003d402a080824210d08084d9f60480c410048008005010050a228002e048692000c003120709a02324202a210000030e00400005020804c118241640598c200c300081400a07000c2481160451a9144481c0667520280909646010904bd1000048600841008801510000004540088041080309000045e90484031348080a02573301c091144ac5103440921800702a01408006180218cd0134120c419008205000010038600000422a02126202c87024600180024b0903a000a228500405000800900411809033cd9080858421208082a015e002388e14a002ad0180d42a14600748830886b2680400085447a017280114e00a04808896a484900164d0788802488419008003c80831011c00100a8c40c02004022840800183c00825625225410048001008045217880419910298c5e002b9310026105281322002031c1a424449824f5c980b18400082184198084481101402313060000841000720158400a487454806808820028a0ee264d200faa140000a3180000908489008201004e488024208106086005600009100e2c0c80100009642c04020120080108008008d8418027041624c0040148003000001c62a620420150a090048948538008382810080001c141440410260443009000404080a075d2a0410404530010040300818c004125260901808820c20a8748424baa09cc0d0234c1394505040000971e042005065d42101060084424403001412601500c42008ac08800e10c840014c020202838960410145000010408028a8440055200025180146093040b0003218080a63611d0a80c2a8850801ba202820434d301413248001008c401150100102200180239ea5840691062202c1c02024a10100192245a05021130101315a03609c402eb1803241408c0a300e04841572d311a500421111a402b108240440001060220060586090801a9220044ac05a102110904190404042101008c030013201821b54541c2000e806a413350100291048910a4040284c08000057140a20044224503120884070800208402944000010a020687044988540004759021111072108b01d20c01484282259098109041000726301409228110501001800025864d888891202146d9094083886a041124200a8c09bd22930326220958032688004100554018300040056d822c00b02023c2c540514e202e9060044088204233b4009c00480c18201100000240864890610d02400ca6b421c080329709aae480aa10821800914020021223010100010840e80c14b02031222c0a0af13086200d20142860184108b882010494a965c15890812225064b05c21089684805200c8a2c10c80812a4919250c80940206045918440169603f022411c00f0a30c40080340070000c000802a080cc160620c84258130c3c2f7010910044122010242d504ae0310f06018803a0508c9d682a2001084a02212800460640e057241004801215e8a82b18b0109f010042300208418a009004120449801213d484120040000280d11b0d21448ec004f45400da100c302920a0000800251200232c2021124c8c2801044300886c4e115055c140c00507a108401d41145872f0209018500a2031b08608088120100840c46020108e024802044b4304006488f0030c660490f9480cd20829108840120a0084d1819100e004a0631d1800161e48785c0c00041088000801c30242b205920608410010a00003110000568b1254420000308815081020883011011b04930401000010ea8009460004300000c1c440620002010600012d6081d2080059102c25820a80068000094c0c0100445004210055002023002b1842201087040081011202d7c1c00088084211cdc8050c0007341901338c4025c006000400006b2480000402230254400a0056c0d116329124d00a0881284070a618d0a4c025640dad106002010041eb2001905836102120002d060f2ea53a01a8110402201da0a8004580a406024905aa55110a0a806e00f14540062214240ba01062005000025240800828c04201c03a199109040f840024000820008009004a1829903149300cb850260b240200a7801ac2fc94428b62e7e98edc65f9d1b4508a4fd0c)]
    apply PowerfulCofactorCharts.singleton_grid (-82719) 243080 792 19008 256 classes (36,17) 395 396 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256769Form295

namespace FusedCofactor256769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360475794) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256769^2) : False := by
  apply PowerfulCofactorCharts.exclude 256769 360475794 507 [(-217569,136360),(-82719,243080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor256769Form140.verified
  · exact FusedCofactor256769Form295.verified
end FusedCofactor256769

namespace FusedCofactor256801Form276
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360445848 (-104449) 234600 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 360445848 792 19008 (-104449) 234600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-104449) 234600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,5,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-104449) 234600 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256801Form276

namespace FusedCofactor256801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360445848) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256801^2) : False := by
  apply PowerfulCofactorCharts.exclude 256801 360445848 507 [(-104449,234600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256801Form276.verified
end FusedCofactor256801

namespace FusedCofactor256849Form265
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360400939 (-116399) 228960 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 360400939 792 19008 (-116399) 228960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-116399) 228960 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,5,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-116399) 228960 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256849Form265

namespace FusedCofactor256849Form320
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360400939 (-52049) 251520 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 360400939 792 19008 (-52049) 251520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-52049) 251520 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,5,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-52049) 251520 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256849Form320

namespace FusedCofactor256849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360400939) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256849^2) : False := by
  apply PowerfulCofactorCharts.exclude 256849 360400939 507 [(-116399,228960),(-52049,251520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor256849Form265.verified
  · exact FusedCofactor256849Form320.verified
end FusedCofactor256849

namespace FusedCofactor256873Form237
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360378491 (-144535) 212352 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 360378491 792 19008 (-144535) 212352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-144535) 212352 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,5,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-144535) 212352 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256873Form237

namespace FusedCofactor256873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360378491) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256873^2) : False := by
  apply PowerfulCofactorCharts.exclude 256873 360378491 507 [(-144535,212352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256873Form237.verified
end FusedCofactor256873

namespace FusedCofactor256889Form83
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360363527 (-243111) 83000 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 360363527 792 19008 (-243111) 83000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-243111) 83000 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,5,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-243111) 83000 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor256889Form83

namespace FusedCofactor256889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360363527) (cop : x.Coprime y) (eq : x^4+y^4=b^3*256889^2) : False := by
  apply PowerfulCofactorCharts.exclude 256889 360363527 507 [(-243111,83000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor256889Form83.verified
end FusedCofactor256889

namespace FusedCofactor257017Form331
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360243871 (-37895) 254208 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 360243871 792 19008 (-37895) 254208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-37895) 254208 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,5,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-37895) 254208 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257017Form331

namespace FusedCofactor257017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360243871) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257017^2) : False := by
  apply PowerfulCofactorCharts.exclude 257017 360243871 507 [(-37895,254208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257017Form331.verified
end FusedCofactor257017

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table256769 : choices 32096 32 [256769,256801,256849,256873,256889,257017] #[0,461,3,491,0,3,11,5,3,13,0,3,5,0,3,0,31,3,109,7,3,19,5,3,293,29,3,5,11,3,157,0] := by unfold choices; decide +kernel
theorem exclude256769to257025 {b k x y : ℕ} (lo : 256769≤k) (hi : k<257025) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table256769 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor256769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360475795^3*256769^2).trans z)) limit
  · apply FusedCofactor256801.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256801^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360445849^3*256801^2).trans z)) limit
  · apply FusedCofactor256849.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256849^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360400940^3*256849^2).trans z)) limit
  · apply FusedCofactor256873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360378492^3*256873^2).trans z)) limit
  · apply FusedCofactor256889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (256889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360363528^3*256889^2).trans z)) limit
  · apply FusedCofactor257017.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257017^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360243872^3*257017^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor257041Form55
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360221446 (-250991) 55440 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 360221446 792 19008 (-250991) 55440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-250991) 55440 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,5,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-250991) 55440 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257041Form55

namespace FusedCofactor257041Form105
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360221446 (-234991) 104160 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 360221446 792 19008 (-234991) 104160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-234991) 104160 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-234991) 104160 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257041Form105

namespace FusedCofactor257041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360221446) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257041^2) : False := by
  apply PowerfulCofactorCharts.exclude 257041 360221446 507 [(-250991,55440),(-234991,104160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257041Form55.verified
  · exact FusedCofactor257041Form105.verified
end FusedCofactor257041

namespace FusedCofactor257057Form151
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360206499 (-211455) 146168 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 360206499 792 19008 (-211455) 146168 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-211455) 146168 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,5,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-211455) 146168 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257057Form151

namespace FusedCofactor257057Form356
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360206499 (-3585) 257032 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 360206499 792 19008 (-3585) 257032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3585) 257032 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,5,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,4,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3585) 257032 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257057Form356

namespace FusedCofactor257057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360206499) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257057^2) : False := by
  apply PowerfulCofactorCharts.exclude 257057 360206499 508 [(-211455,146168),(-3585,257032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257057Form151.verified
  · exact FusedCofactor257057Form356.verified
end FusedCofactor257057

namespace FusedCofactor257161Form245
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360109377 (-137111) 217560 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 360109377 792 19008 (-137111) 217560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-137111) 217560 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-137111) 217560 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257161Form245

namespace FusedCofactor257161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360109377) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257161^2) : False := by
  apply PowerfulCofactorCharts.exclude 257161 360109377 508 [(-137111,217560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257161Form245.verified
end FusedCofactor257161

namespace FusedCofactor257177Form259
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360094441 (-123015) 225848 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 360094441 792 19008 (-123015) 225848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-123015) 225848 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,5,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-123015) 225848 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257177Form259

namespace FusedCofactor257177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360094441) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257177^2) : False := by
  apply PowerfulCofactorCharts.exclude 257177 360094441 508 [(-123015,225848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257177Form259.verified
end FusedCofactor257177

namespace FusedCofactor257249Form220
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360027248 (-160449) 201080 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 360027248 792 19008 (-160449) 201080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-160449) 201080 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,5,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-160449) 201080 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257249Form220

namespace FusedCofactor257249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360027248) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257249^2) : False := by
  apply PowerfulCofactorCharts.exclude 257249 360027248 508 [(-160449,201080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257249Form220.verified
end FusedCofactor257249

namespace FusedCofactor257273Form308
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 360004857 (-67545) 248248 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 360004857 792 19008 (-67545) 248248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-67545) 248248 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,5,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,5,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-67545) 248248 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257273Form308

namespace FusedCofactor257273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 360004857) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257273^2) : False := by
  apply PowerfulCofactorCharts.exclude 257273 360004857 508 [(-67545,248248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257273Form308.verified
end FusedCofactor257273

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table257025 : choices 32128 32 [257041,257057,257161,257177,257249,257273] #[3,7,0,3,0,5,3,11,7,3,5,37,3,389,47,3,13,0,3,0,5,3,7,23,3,5,71,3,0,7,3,0] := by unfold choices; decide +kernel
theorem exclude257025to257281 {b k x y : ℕ} (lo : 257025≤k) (hi : k<257281) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table257025 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor257041.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257041^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360221447^3*257041^2).trans z)) limit
  · apply FusedCofactor257057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360206500^3*257057^2).trans z)) limit
  · apply FusedCofactor257161.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257161^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360109378^3*257161^2).trans z)) limit
  · apply FusedCofactor257177.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257177^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360094442^3*257177^2).trans z)) limit
  · apply FusedCofactor257249.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257249^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360027249^3*257249^2).trans z)) limit
  · apply FusedCofactor257273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤360004858^3*257273^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor257281Form300
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359997394 (-77281) 245400 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 359997394 792 19008 (-77281) 245400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-77281) 245400 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,5,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-77281) 245400 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257281Form300

namespace FusedCofactor257281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359997394) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257281^2) : False := by
  apply PowerfulCofactorCharts.exclude 257281 359997394 508 [(-77281,245400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257281Form300.verified
end FusedCofactor257281

namespace FusedCofactor257297Form236
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359982470 (-145905) 211928 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 359982470 792 19008 (-145905) 211928 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-145905) 211928 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,5,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-145905) 211928 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257297Form236

namespace FusedCofactor257297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359982470) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257297^2) : False := by
  apply PowerfulCofactorCharts.exclude 257297 359982470 508 [(-145905,211928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257297Form236.verified
end FusedCofactor257297

namespace FusedCofactor257321Form205
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359960086 (-173271) 190240 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 359960086 792 19008 (-173271) 190240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-173271) 190240 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,5,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,5,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-173271) 190240 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257321Form205

namespace FusedCofactor257321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359960086) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257321^2) : False := by
  apply PowerfulCofactorCharts.exclude 257321 359960086 508 [(-173271,190240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257321Form205.verified
end FusedCofactor257321

namespace FusedCofactor257329Form48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359952625 (-252721) 48480 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 359952625 792 19008 (-252721) 48480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-252721) 48480 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,5,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-252721) 48480 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257329Form48

namespace FusedCofactor257329Form280
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359952625 (-100529) 236880 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 359952625 792 19008 (-100529) 236880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-100529) 236880 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,5,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,5,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-100529) 236880 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257329Form280

namespace FusedCofactor257329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359952625) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257329^2) : False := by
  apply PowerfulCofactorCharts.exclude 257329 359952625 508 [(-252721,48480),(-100529,236880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257329Form48.verified
  · exact FusedCofactor257329Form280.verified
end FusedCofactor257329

namespace FusedCofactor257353Form328
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359930246 (-42185) 253872 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 359930246 792 19008 (-42185) 253872 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-42185) 253872 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,5,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,4,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-42185) 253872 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257353Form328

namespace FusedCofactor257353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359930246) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257353^2) : False := by
  apply PowerfulCofactorCharts.exclude 257353 359930246 508 [(-42185,253872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257353Form328.verified
end FusedCofactor257353

namespace FusedCofactor257401Form80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359885499 (-244601) 80160 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 359885499 792 19008 (-244601) 80160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-244601) 80160 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,5,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-244601) 80160 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257401Form80

namespace FusedCofactor257401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359885499) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257401^2) : False := by
  apply PowerfulCofactorCharts.exclude 257401 359885499 508 [(-244601,80160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257401Form80.verified
end FusedCofactor257401

namespace FusedCofactor257473Form327
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359818403 (-43615) 253752 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 359818403 792 19008 (-43615) 253752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-43615) 253752 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,5,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-43615) 253752 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257473Form327

namespace FusedCofactor257473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359818403) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257473^2) : False := by
  apply PowerfulCofactorCharts.exclude 257473 359818403 508 [(-43615,253752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257473Form327.verified
end FusedCofactor257473

namespace FusedCofactor257489Form292
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359803497 (-86961) 242360 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 359803497 792 19008 (-86961) 242360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-86961) 242360 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,5,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,5,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-86961) 242360 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257489Form292

namespace FusedCofactor257489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359803497) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257489^2) : False := by
  apply PowerfulCofactorCharts.exclude 257489 359803497 508 [(-86961,242360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257489Form292.verified
end FusedCofactor257489

namespace FusedCofactor257497Form59
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359796045 (-250535) 59472 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 359796045 792 19008 (-250535) 59472 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-250535) 59472 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,4,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-250535) 59472 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257497Form59

namespace FusedCofactor257497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359796045) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257497^2) : False := by
  apply PowerfulCofactorCharts.exclude 257497 359796045 508 [(-250535,59472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257497Form59.verified
end FusedCofactor257497

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table257281 : choices 32160 32 [257281,257297,257321,257329,257353,257401,257473,257489,257497] #[0,3,0,5,3,0,0,3,5,0,3,7,163,3,19,0,3,59,5,3,43,101,3,5,0,3,0,0,3,47,11,3] := by unfold choices; decide +kernel
theorem exclude257281to257537 {b k x y : ℕ} (lo : 257281≤k) (hi : k<257537) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table257281 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor257281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359997395^3*257281^2).trans z)) limit
  · apply FusedCofactor257297.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257297^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359982471^3*257297^2).trans z)) limit
  · apply FusedCofactor257321.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257321^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359960087^3*257321^2).trans z)) limit
  · apply FusedCofactor257329.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257329^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359952626^3*257329^2).trans z)) limit
  · apply FusedCofactor257353.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257353^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359930247^3*257353^2).trans z)) limit
  · apply FusedCofactor257401.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257401^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359885500^3*257401^2).trans z)) limit
  · apply FusedCofactor257473.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257473^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359818404^3*257473^2).trans z)) limit
  · apply FusedCofactor257489.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257489^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359803498^3*257489^2).trans z)) limit
  · apply FusedCofactor257497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359796046^3*257497^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor257561Form244
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359736440 (-138489) 217160 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 359736440 792 19008 (-138489) 217160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-138489) 217160 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,5,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-138489) 217160 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257561Form244

namespace FusedCofactor257561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359736440) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257561^2) : False := by
  apply PowerfulCofactorCharts.exclude 257561 359736440 508 [(-138489,217160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257561Form244.verified
end FusedCofactor257561

namespace FusedCofactor257617Form136
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359684305 (-220625) 133008 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 359684305 792 19008 (-220625) 133008 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-220625) 133008 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-220625) 133008 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257617Form136

namespace FusedCofactor257617Form279
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359684305 (-101935) 236592 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 359684305 792 19008 (-101935) 236592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-101935) 236592 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,5,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,5,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,4,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-101935) 236592 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257617Form279

namespace FusedCofactor257617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359684305) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257617^2) : False := by
  apply PowerfulCofactorCharts.exclude 257617 359684305 508 [(-220625,133008),(-101935,236592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257617Form136.verified
  · exact FusedCofactor257617Form279.verified
end FusedCofactor257617

namespace FusedCofactor257657Form341
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359647078 (-25095) 256432 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 359647078 792 19008 (-25095) 256432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-25095) 256432 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,5,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,5,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,4,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2),
      (59,16,4,3,0x22b62183e7b92bb,0x13a4210591409001040806a18c20144118092a8d408084045a053185041060a01301b14a000091026144000f2a104340108213c0404a10044010ecd05508051853002022110907088100b888182e800000f84050420854840124844004504980102883102504503400c5c88220890524a0dc082440100022c6c8441624100040242018b341a0c00202c0076a3820021740c40988ca2a001402cd010003a0c294a88112682890a0000900008404000f22b816581e60420200b4043240c4804070351402461841900381052882f22004359094080811c0888018880842580162060462090020082c1006a2023000b092043243000481028d005800c01201922210855ca596300c401014000500040405ce8a0910400224118904210180c06a0065028004c52009400004293310a13610405810818604228b8064100212004845415188010002b96018018064420110a0388289237ac0010106022001719380403084054108826428f0010b422000d102081002453210a0382600209601a61401010480072380989814840a2406450070000c0290a1088c002810602c85000120c0126561a20253840102420245d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-25095) 256432 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257657Form341

namespace FusedCofactor257657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359647078) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257657^2) : False := by
  apply PowerfulCofactorCharts.exclude 257657 359647078 508 [(-25095,256432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257657Form341.verified
end FusedCofactor257657

namespace FusedCofactor257689Form125
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359617304 (-226439) 123000 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 359617304 792 19008 (-226439) 123000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-226439) 123000 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,5,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-226439) 123000 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257689Form125

namespace FusedCofactor257689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359617304) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257689^2) : False := by
  apply PowerfulCofactorCharts.exclude 257689 359617304 508 [(-226439,123000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257689Form125.verified
end FusedCofactor257689

namespace FusedCofactor257713Form273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359594977 (-108655) 233688 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 359594977 792 19008 (-108655) 233688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-108655) 233688 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,5,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-108655) 233688 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257713Form273

namespace FusedCofactor257713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359594977) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257713^2) : False := by
  apply PowerfulCofactorCharts.exclude 257713 359594977 508 [(-108655,233688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257713Form273.verified
end FusedCofactor257713

namespace FusedCofactor257729Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359580094 (-252321) 52520 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 359580094 792 19008 (-252321) 52520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-252321) 52520 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-252321) 52520 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257729Form52

namespace FusedCofactor257729Form340
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359580094 (-26529) 256360 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 359580094 792 19008 (-26529) 256360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26529) 256360 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,5,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,5,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26529) 256360 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257729Form340

namespace FusedCofactor257729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359580094) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257729^2) : False := by
  apply PowerfulCofactorCharts.exclude 257729 359580094 508 [(-252321,52520),(-26529,256360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257729Form52.verified
  · exact FusedCofactor257729Form340.verified
end FusedCofactor257729

namespace FusedCofactor257737Form61
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359572653 (-250295) 61488 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 359572653 792 19008 (-250295) 61488 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-250295) 61488 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,5,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,4,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,4,3,0x22b62183e7b92bb,0x4000241a6002220cd14969181040840600029060260040520c4280020086004024201a00300e643518019c020060862042510004813c41909a0c104000615a8000241488a6006cc01c25062a20c040f430160022045108080080791a3583120102c8204a4a032704ce020004042408524008801092001210180018114084ca0ed894804202000a8b01108004805100000806e0434404448020204088800a81000468051c560044963084e22009918097408007202100e10001620820004149040408209061100408240088510c04000248025416100350402006b432a13a0868041cc209889c8320c00470c84509257800a628332414040501bd0000c040802073024050c80200a0809428426ec0520110aa2e00990b80060802f04406869b081c50ef20450201130850000000988700002a7462325520129549a084303a38200c132009c04050242258020040024a04c8000c091142b0f05400a6001c150a04000038400018a0005808115cd00831a0a090140841100098a8cc258640880844400a08005a00324160b5030a820304d106112114b42850422c034172a108184800000a18900464140914cda5d49de7c1846d44),
      (61,14,4,3,0x1713e6940a59f23b,0x9545044c8828aa549a833d0bcc159202a18c1ce0c615070c12425a424830e0c9a03a170164c195268730ce164a949d501cb4e02ae48070bd33ccbd0e018012a68c595200777414ca053282ee103d5c2790eaf0229110ac2435088963824168c5a0907116908139c8109688016770303b9a0056d0090660900b6b8d35d4000aeb2c6297173108ce8e9400382d703ad07004a3013542ac80c52426a1e739e159084133c089103cc82962e4137b209d1a2691605bda068964e340c08c40c0b1d7e055850a1aa07e539442048108a72f4306137ec860c2d8c44d952a6c88c64e9c590609a3972274e2c8304d1cb931889b2a54d9118da18309bf6430616a728840902114e5bf02ac2850d503f1c6818118818163b348b02ded0344b22c5c826f6413a342099e044881e641484d43ce73c2b21051809aa1564062900705ae075a0e0094b8b988467474a31a6ba80015d658cb680483304805b5002cee0607734008b48409ce4084b4470482d18b4120e3488856121a8444b207ab84f21d5e043ba0a6502994177300254d18b2a400e0385e99e65e870093aa03969c055c94a934398670b254819340742e02c9838609212d212418705431839c18c2a0a4d419e85e60ac912a8a0899105154b713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-250295) 61488 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257737Form61

namespace FusedCofactor257737Form291
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359572653 (-88375) 242112 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 359572653 792 19008 (-88375) 242112 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-88375) 242112 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,5,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,4,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-88375) 242112 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257737Form291

namespace FusedCofactor257737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359572653) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257737^2) : False := by
  apply PowerfulCofactorCharts.exclude 257737 359572653 508 [(-250295,61488),(-88375,242112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257737Form61.verified
  · exact FusedCofactor257737Form291.verified
end FusedCofactor257737

namespace FusedCofactor257753Form187
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359557773 (-187815) 176528 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 359557773 792 19008 (-187815) 176528 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-187815) 176528 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,5,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,5,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-187815) 176528 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257753Form187

namespace FusedCofactor257753Form248
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359557773 (-134745) 219728 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 359557773 792 19008 (-134745) 219728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-134745) 219728 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-134745) 219728 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257753Form248

namespace FusedCofactor257753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359557773) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257753^2) : False := by
  apply PowerfulCofactorCharts.exclude 257753 359557773 508 [(-187815,176528),(-134745,219728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257753Form187.verified
  · exact FusedCofactor257753Form248.verified
end FusedCofactor257753

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table257537 : choices 32192 32 [257561,257617,257657,257689,257713,257729,257737,257753] #[7,5,3,0,13,3,5,7,3,11,0,3,53,31,3,0,5,3,167,0,3,5,0,3,0,0,3,0,7,3,13,5] := by unfold choices; decide +kernel
theorem exclude257537to257793 {b k x y : ℕ} (lo : 257537≤k) (hi : k<257793) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table257537 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor257561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359736441^3*257561^2).trans z)) limit
  · apply FusedCofactor257617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359684306^3*257617^2).trans z)) limit
  · apply FusedCofactor257657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359647079^3*257657^2).trans z)) limit
  · apply FusedCofactor257689.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257689^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359617305^3*257689^2).trans z)) limit
  · apply FusedCofactor257713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359594978^3*257713^2).trans z)) limit
  · apply FusedCofactor257729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359580095^3*257729^2).trans z)) limit
  · apply FusedCofactor257737.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257737^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359572654^3*257737^2).trans z)) limit
  · apply FusedCofactor257753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359557774^3*257753^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor257833Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359483393 (-256265) 28392 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 359483393 792 19008 (-256265) 28392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-256265) 28392 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,5,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,5,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,5,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,4,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-256265) 28392 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257833Form28

namespace FusedCofactor257833Form197
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359483393 (-180215) 184392 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 359483393 792 19008 (-180215) 184392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-180215) 184392 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,5,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,5,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,5,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-180215) 184392 792 19008 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257833Form197

namespace FusedCofactor257833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359483393) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257833^2) : False := by
  apply PowerfulCofactorCharts.exclude 257833 359483393 508 [(-256265,28392),(-180215,184392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor257833Form28.verified
  · exact FusedCofactor257833Form197.verified
end FusedCofactor257833

namespace FusedCofactor257857Form324
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359461087 (-47905) 253368 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 359461087 790 18960 (-47905) 253368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-47905) 253368 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,5,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,5,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,4,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba),
      (61,14,4,3,0x1713e6940a59f23b,0x3060410480000c40088804c0168032000b0000c8d00141001c4002284420040002185800244212088068022422244252046008802100800000072916990400000068d5004110083331048200310015082450a00011001000312504460043004d02020002800501840c810004242018250002887008121000014400c04009482d300021198420220230008101202884a0810350a0002880020408c009806100c4802190280000b0200080000669005ba08042041208968042440005044203000600101b41201c1904144000090500408040021c0078c026042076420002113813032002200002200260640e4420002137021032018f001c20010081005048000114104c1c02416c040030006021105000112100b4882410210082ed004b30000080020680000a04c20091804300c801881020008a000285604082908a024040800620220210cc4200065a09480101801140000424080708a000520c02121000409810c05000a00020205900610031105246000400440002851208540046002090466608044100558b000000104cb44a700000008042008803102521122212200b0088242112000d0c20001002110a20011c0041400589800068002600b40190088801180000904103060000000000000000),
      (67,7,4,3,0x359c281ba27ebc653,0x24a0080e82051203501458022a311450030b1fa9800000003040210a5001010eac2984801080e1308c42a010050009134942e10502145070808300f8402064101c001c824035006f0100066a000a406250860228912244288801930289980809019a20110585014161084812103805060d0c180c00801082001e42802bd0122a0e0283a00413428a001925802088401410861a28c20432460831420100498301025542a01429440a111034031234020612c8e9a10000020880c50c540414410071210340a4a0041246001940032909206c7002c0040f0c60480c421331984221000815000a144482b0508811a1c2040070104d0066c192489004012852040902918808a400011d110000be65058080084404e2194c03007815074088002056004448e900890548c4c58010220422a888400489020aa488480592510104b01400528110a007c0312b4904840200428a7108310083108530212c0484025a082061242004080da5a4042a41a052a010090a0c403830e04101848224c81062801822245808104e0080224c5300090451245960800a01114020106a8e45080608400e718422f0004002b0057402001491a0421094a8503900c001902b0070424c018208a6208188033082292020c4548003758800044892060380802c300f842096c90012081213000398ce81204020110444480602126261202d04455501440142890a0c0e02188800c0402207303128098848400038cd4061027c000c2022441840c002e84001b5001b1359c281ba27ebc652)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-47905) 253368 790 18960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257857Form324

namespace FusedCofactor257857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359461087) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257857^2) : False := by
  apply PowerfulCofactorCharts.exclude 257857 359461087 508 [(-47905,253368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257857Form324.verified
end FusedCofactor257857

namespace FusedCofactor257921Form89
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359401621 (-242079) 89000 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 359401621 790 18960 (-242079) 89000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-242079) 89000 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,6,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,5,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,5,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-242079) 89000 790 18960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257921Form89

namespace FusedCofactor257921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359401621) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257921^2) : False := by
  apply PowerfulCofactorCharts.exclude 257921 359401621 508 [(-242079,89000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257921Form89.verified
end FusedCofactor257921

namespace FusedCofactor257953Form297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359371897 (-81535) 244728 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 359371897 790 18960 (-81535) 244728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81535) 244728 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,6,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,5,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,5,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81535) 244728 790 18960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257953Form297

namespace FusedCofactor257953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359371897) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257953^2) : False := by
  apply PowerfulCofactorCharts.exclude 257953 359371897 508 [(-81535,244728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257953Form297.verified
end FusedCofactor257953

namespace FusedCofactor257993Form323
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 359334750 (-49335) 253232 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 359334750 790 18960 (-49335) 253232 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49335) 253232 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,7,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,6,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,5,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,5,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,4,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49335) 253232 790 18960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor257993Form323

namespace FusedCofactor257993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 359334750) (cop : x.Coprime y) (eq : x^4+y^4=b^3*257993^2) : False := by
  apply PowerfulCofactorCharts.exclude 257993 359334750 508 [(-49335,253232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor257993Form323.verified
end FusedCofactor257993

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table257793 : choices 32224 32 [257833,257857,257921,257953,257993] #[3,71,103,3,5,0,3,19,0,3,7,13,3,29,5,3,0,7,3,5,0,3,61,107,3,0,19,3,67,5,3,7] := by unfold choices; decide +kernel
theorem exclude257793to258049 {b k x y : ℕ} (lo : 257793≤k) (hi : k<258049) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table257793 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor257833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359483394^3*257833^2).trans z)) limit
  · apply FusedCofactor257857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359461088^3*257857^2).trans z)) limit
  · apply FusedCofactor257921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359401622^3*257921^2).trans z)) limit
  · apply FusedCofactor257953.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257953^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359371898^3*257953^2).trans z)) limit
  · apply FusedCofactor257993.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (257993^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤359334751^3*257993^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt256001:k<256257
  · exact exclude256001to256257 (by omega) (by omega) pr co eq lim
  by_cases lt256257:k<256513
  · exact exclude256257to256513 (by omega) (by omega) pr co eq lim
  by_cases lt256513:k<256769
  · exact exclude256513to256769 (by omega) (by omega) pr co eq lim
  by_cases lt256769:k<257025
  · exact exclude256769to257025 (by omega) (by omega) pr co eq lim
  by_cases lt257025:k<257281
  · exact exclude257025to257281 (by omega) (by omega) pr co eq lim
  by_cases lt257281:k<257537
  · exact exclude257281to257537 (by omega) (by omega) pr co eq lim
  by_cases lt257537:k<257793
  · exact exclude257537to257793 (by omega) (by omega) pr co eq lim
  exact exclude257793to258049 (by omega) (by omega) pr co eq lim
