import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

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


namespace FusedCofactor38417Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1279053968 (-38415) 392 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1279053968 1492 35808 (-38415) 392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38415) 392 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,6,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38415) 392 1492 35808 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38417Form1

namespace FusedCofactor38417Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1279053968 (-34545) 16808 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 1279053968 1492 35808 (-34545) 16808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-34545) 16808 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,6,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x116e40405004620e50c0002100c621103105a26a84009942610138111063300203005a048ec80d101624280040330204030d24a910036100201106ca191400d0251846620040b01080580b2802ab5000000e01440c0c95a0020009648025a090118230340030440300d8100800ba999447090002700970081c4ca108124c2280824245031000851090ac88703182116044ae20229042b01908688851001184be080a190602c002642480001c0040001f0d896183500842009c2642050e490114a2184017a1811050208651203d60420a188ad940001c680c810c8104808114203406805010880b84000a202240430d10ca2080000b062880058a000140018b32082d56585a20011601424444000044166284102c08404118c44a2100080605065001180252208480200b1230d0066c3405a30018009028b007160000900440505180909080098824823c168040130228d129828d30001019c020c0313c400400c94168bc0824008a3414202246851a200010a0120706011ad00808a40a40c4140c5100301c88b0d040c02a604420260080a029401304018a0112008c58080180a125451234a4080430a10026000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-34545) 16808 1492 35808 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38417Form44

namespace FusedCofactor38417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1279053968) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38417^2) : False := by
  apply PowerfulCofactorCharts.exclude 38417 1279053968 197 [(-38415,392),(-34545,16808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor38417Form1.verified
  · exact FusedCofactor38417Form44.verified
end FusedCofactor38417

namespace FusedCofactor38449Form132
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1278344189 (-3601) 38280 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1278344189 1490 35760 (-3601) 38280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3601) 38280 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3601) 38280 1490 35760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38449Form132

namespace FusedCofactor38449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1278344189) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38449^2) : False := by
  apply PowerfulCofactorCharts.exclude 38449 1278344189 197 [(-3601,38280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38449Form132.verified
end FusedCofactor38449

namespace FusedCofactor38497Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1277281366 (-38335) 3528 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1277281366 1490 35760 (-38335) 3528 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38335) 3528 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,7,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,6,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x10180c107904890c0544295809400010108812a4d00ad164cc2043180062160800143894b84451086194004012b91411000810b54c0000818509485914008051862b0600413006249104038001540a09030485048060256a429800c0001016e8020a0822224802500814588a268491408905508364112007706284484244006405190182061b0430000481a6b24201257620041a88a09e0108345052201b00235a8088b100810f00020a4403c041098003042580351d20200f1005350608000f93130030e2c009181a101138270a0242592118a0c0885c880400464015062480400c6084802146130060c0020008a9e200025040d01100a07400480020c9a2318041b1506120e70100471390020800dc0020320140b0820810201612092080a4124c028c0043040002c880a11a1275008c00420e01462048220802214b000200151c2a080c32980310185444701208038009d85a0500601011230a472830a0070140700a8822480f9026241008081158a000a401414b07903212a9326020000038884042382098c04a0802948852011044012319000a0004900420d2168812094820520ab4011180003070b8000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x1c9c6032204aa0149c10810c010884a0004c44000718812308ac202c811100528e081d2040492460012411a00048a481d4580940488410e4022820900311682005880080d753250030240e50000e2a4898c4129c60018260aa200008004e40214433040034240638c400300021000c410a81899d2ea74c0611c1002009104212d0b960803220b985101380c1608420a06082a0801298058a07a4140023905a608410400c01530081086d887051040a4220489612e020ca48259868418004ac83940326060340071a20c8516502423002e4004d22e2840210978102922300402d0440000840b005e5204821065f80844051224029208c0d060280840a48870004480488441602a814290008100810b30078544a8504100004a440c91a4093c4100c01a21a9848c8380a008815e2180500814117046f420015308000a22a30922b0b480a00188d324107888402c4a0a0540502810401342905a001032006008d04002107c38020224401110c851404800d04005000808d89509420a00c1808110194c60560280a081925bac04802400005c00c14319513c0004227140c00005228804910181e200010c00ca4621149800098810108c0c10021b8420024206e901c40821a0b20222a045830890d348e250a22024c2022010004b170824821604e48c8440002002849c620040346425954701009d101281202808301094b02a020553b0024a42080694098204818035040044d00c0ef082014b6000589d861508084c50104140810904c00000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0x1e1240422212421000354830c12009004040124e00540c0408040651130c0050850090413484a80008340024129041854200019100a02016355c010115280912109850070800810218a804037800003212512c810444208008048810320021628a564410010a1c09110261400350108b30408e100048001948d933150100904020215020ce2410b8421004160118048801d4016102c068a8ea140444000128204411300412c401404490c19030470400120020c28d304030c8809001240ca0320270c8a491000c412c0e89220b81021808081024e003422691444028010013282800d11202b00c0028001204a2ef020082028b0c2828089c10110b2034001290821030088c10210282e0200c02d1c08c2014c50100900cf401084a1001684628028201541289a40c00229511a202781631220928020280c405444019220121004c008080528388808923809010588001809105080018019f845c04b80580141008700102814116c48110060380402d02c60710520902011012d41200702828201061a807864220010060002950928629269012a2020d21201200818e94940a488404560018006096a0040180437c40001082c000d1006241441811010862290200836081ac185864006628000791851498463194040000822066a2a80030400008082e084c0105cb8600620046065a8508440060411805139030001018265842007108422e20ca0004998208205800260427a0102095842523820400604a028520004d9295880089c8802e0008284e401008061082250d5105d2c02a4a082009402211640109c8c408222aa1c098c06008002a261cc9080f20200061f22a1081c0612200035c22114070106240001164729716b1d977e),
      (73,35,5,3,0x1eb22c742790b8d135f,0x1e35380082303280114578146c370000090895268c0905101f20411044550004425942165c8110065000a00000404c105ba9600184084c1001102080012002110060ca4cc42008a0cad670280ca3022440066102240400005044800404298002800440000041400e00c5171186d024030000090102040204000824040030090802820010010005100480205003433043c362c004600802803000840c50742091800141b0b1a08105b1b00615112004009810c08240000031000400021005006040004091850000001151401178f20a42041400c80ce8080b50a2894c82067436008cb600021840081420008000215c8559012008330130804000280102184200858104001000000098081100108808040082002800108800018160282810806e8028b4629401000504082012000200006850000300801521c59089802c0045a34044005cc01a29062da304a2c019d00110162d1001a00c884d1c25400806000050b000020002402081050004014a3168a00bb00840a0a0340c0000884000a002080100808840044080c80000004001040d080210c20400a0001008640660802404d509d42000080021408010c2000369880361730209948a28568080b98098014102128278f4401454400000050c48100010300500420001000460000012081840c80100244543006c6d04082c686c14000c48217051810800600a008031001a361e10661600502009004500040040020a008480600101208001020102040480000601205b0c47451803801410000011000a000ca10100091050000101220433001122062980a0735a98288021199298300442002400082044004190810c0034aed04190100000280053004409d34214d21100055110441027c04504818b25488480000761b140f514400a60620800e563c000000000000000000),
      (79,28,5,3,0x130b409e755186fd2f37,0x480068680fa600908902b24a000034c0346080540215709002060a10311c6d0412cc0a0020000d8400e100e9085321824112000e01331580438080c040704231024120a80b721451021001045078a1081409e1532218080050300882d601a0025c418062701006114129a310018ca0000856a0012505340806401454b00c0268900218009700322405238684802129102c14001b1504811819810aa423012800216a07200c204a07824201b00061540119800904182111e4460ac100a700004248ac5914a002219011344468424441009c049720a3028094010408680a80201238ce248b625044008208804893822406e0044020003d719822c0003c10020b3030157000300b2c1820025100028603480008c317a80c800a0a9302268840409442384088040104e3810204881e01310c31a2a11180326209034281401c420114400040554d278640002806011c660018e9ac0800606040081a154a04988c0001c5a0a004a40894102248301810c0aa49081a01622c018104a460140c50d203008120663d08a08088320410104811304207c40204540c0e21490209090d10900414104e388c8509001202c1522010619d0400c5401006d008c4259114021000c216e0286e4208188460600322011426056047142431001830208220240c138012415aa09148040610001456a88a902638416b420800044a2941c004065022828007c04043624107c0412400e2833915a00200050208810a30424d102061525021000000246816808fb2ee204402309200888044c28052420a2064084448c4020910822862cc1010204118100485483a02e00036a8200264a4231040018284803842c0a3562844150050428810162344218103c80225049c0456071200342499800280015018040889893892083412044101048b409ccf401490a80a0a044000a8120965a00a014008a4405e414c50006000a214e00001a0150a70c80461111044a818e340625000410000b0a8642912186a124c3002c041b001802c00c034a04801070c829000ce4612690040a1448084c20129a08608132048906c9214028110205080000000000000000000),
      (83,64,5,3,0x26873a80b1372fea31e9b,0x188c1808900f60034e051c0404040e1104060403201302e102d2125a344006975462f400910a020116620020e800330001a020121212405080084242204000d0a8030087d0a14660c94208004100aa80650800007539814008a4c0339844f19ecaa08002884a020ac11056178601002624c3d04b041140c48c1a35f0430400920200a020048113140224022022085428000048200480e8002486020089d90b0507022112a41832021d2488341a126d0505110a0030081500200450280001342140010215080080002000001002cc35980065111223eb2089018d4a30a40188418040080002808c1e807030d18c2183052818400384104100041489611854a098880510d487e003ca2a0066630201882004b4435897852301344671cb2004143290604b96010394c3200aa6084a4425918320124a24438a3e4404c15680a0a5f5004107040c34000810004400c669130270100d184a4914022008200811240e2048542000010250204611200ca20427394b2540131002950a00c5780b426802c448ac1e04018a5063210e2900405008010460140e4020b19184853005913071362c0e10121819058288ad545400208c00c04010000a0a22802c28800002400980204b08ab80002fa347100c033610800200004400041824041c230210400042203400008440123210620e032e7a1100468d00340260432cb1d2048a043400148c41300030004411150a11209cc21251d0c05f04a0010006800200320045408041a0082480410005803001100218830c00040004040881262408019001252000840090405041828206000c30400081009800080814014a040528c0016003ba32818a1469083002290090002410c884802f807d3085b1801012014000414800004220800ef088408444c96558589541b0a834031d09126108c820200b1a82d0543935880d0b081090a02089400000400010090220a0400c898b60b20a4484128241158b086800b4a02244c8136ac22a83b60e5012a00303880000601180812490241801004140cb0002121084149600008045ca0400000000801083006801c0401510e0a2031544850199171018128a0a0000e000080c0cb144003027c48a34927231604f74c00200002d681087c0012001a001200200a210402202022006244a023040e822d00140e2fca0200300001088948888000000000000000000000),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x418082800a80120232448a0400d200120392080831325518a880200a4583e0105802a482003441200280c3821203448060510980001882464c48f013ba10008108a0145186828c02281a055500608311041221002803e40601200009c208802248014b06c120a144041000a520064800285c80480140820802ea058414043015c02063515190a94c800c20061b602892262440f20518899894000b0449510411030cd399000c101003604042ae08410b0040824224100c00614a42010a410202082010548922901a2180126209b0122319690114004122198244040a0c204216049860410014c20010a088013006543000063a2201e1285c00a50448c1801910ac5006004e028c81c880e45909304080040023864404401b10e69e10022034830220605090d3ac39390040042521a4a4209d41000462d000ad4005678140d4014481242c38c6e0e08400406801c20855259188000199e4408a2a402009458026800409115048a60384c104500c118c100b0489230c024000942244d411409040192a0d2a048408c821208302308100a252055a4525ca10165200010100d20202c1a58b209051c08000c083803e12401051824c08000c0063012852500887e1002025a80031a16640810045882c125005008422190c6800017900e43085d002901000004b42a2070644011307022a16900000404a005d08613804f40000b184c2210805005241a08d10040813342c6000ad2020043f08805250a4063001800081920c50401243e00e081800081c5048268d2c1a020258040400025340429d2512d50252280408620608242098810902a582a4c010481441591221480012018624890680418c41805104190e032890544481000b200d14802012a288113ccc00008c4d2550821c00b0100108383b18e1a12409140158140f350015a8005a31000415c821292c2521001004e4e1ae5848503022060960220043cb3846c01101130e20010008106484d138089c098a0390030051a844c00c1891052801d0a43c0222e300006153006400882840021940041030c903421021828101120cc22410014404b4c622406c8232400c22c04a24895040208202041284021294300180412212081006841083aa1010360040418004ce5986044104549106800148cc88c5027811232248a036c30021800994a84c545630201d406101410d02ba00820814009009d0a000930025280041011428241b069400922008821c80002403013e00a004224104460830055502c0a2018a0b0c51402884080042ee407891931208c0000c845030091602420e180a0024116002092a00d0403e0d12802008a8c552646080824e02400258010289126202400a800a080c100000000000000000000000),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x2f600c230a3a3042704c224203954d020a94092942130953212c65915ad10032260188038021d264cc164083803198c68034e0941948600800a6080c01004396070e5040e4711442e50d40d1491002002102805448002102f4410784b4b4284f24aa53148a24684884121303580001641500324e0070443805602044c31018d8343484a3858048002e095ac5808d48172e5202504020e06409b100498026401446009442641048c808224028a95602d8800201d40002a0082388628917640c2ac20c0624820068b8dc10c00014021931244940c6109381068db03b508240008010c121c02039082a00004f84084c42a00149847002261840010345101150ada00388068c34096242a058b0001a2292294220526030405008a41020288935009ac67b1c4980328f6423508782394080490021a6c084000920b50007021c2a80d542d081464704a8870e0800c40c2528201064061208885c012878801144404401240001121110eccd0001145168a0390648826082908747a1918a8a18012952322d0310386e10080a500ce2464a5218d828ad01843801000005981152026ac18f80305c220460479200d061c2e104841a6428b6851890980c10100008a0a1a6b001d16c409201ac00020012a08500c4900081d1884840402438300939080222000415d824a003c00183c008004205621d820485428809818500d08c8022642331914a80c6c4895024089c51208a035812220518b423cb8040014d8e70060820104102020008d30b0112c109104c840421059d6a46142a807049888298910420e2290a0bb290b8e84a6e8284a238210448ca088c90700aa14312b5cd042101099044841a44068658800202041040208300738d9400100e9e2168c5022240d602882451c8812054891b180a944c66213220098858050c0c808a1509020dc235021000801e0c001e002920dd410002220084e48060e1201010908c5c0800491805082a40020001ac024811b45c006b2c28288000404180c848c50b68a132c109043a1c3058024f10310221d0600f8c1ab2025440cd00000400e10c05a8a0d8c2529312398052808043b0e04605a26254a400c28a8c4c2f17084a0832089304e028b45144000599b8444244000124011011144008f0a401d088824301304020a521811800838708a9071314085a15580aa1c207000568248001081b2c2004900814e20f085621378a600c91c6f31ac8056488a02041288050106032502214a24a22c00068d02a123481618b008e002da854404516040010c32200710c94002a1190810f900002a084e0201c2418400800120856e06d8b040e48431814912464c20140001841d8e8b002092301821aa18137448a308e20802a00015c020008da0354a8a012208098904132114803114013200c90046c8130382010520253a74095880d1ad483a000900d0e29096160d8c0461910203500e110700392600541340000d60642410890b122894652a92790a169690f04117a04200091500a0420020044945815853a11447138105387034e10040180832800803094c14839600b18cc600e08134199325c200e008c032260045ad44d31a42654864214a4814a8205954e02122190721062e286218037a0000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0xc0811440810282120009402098810002cfb11211904a4785346b2028980915868e8829020e818100e4030208500100a4000428001e0cd0000880282001008188088c01040808812001b000048262a0c9410ef0580966061870254a08d22ab98c1a8200b210800050445000a860032820002c08d4c21c880441689150b5619083392108568830722cea00952824db41440179018023e0e000002800300202000d2b00c628400092708228000002210124045452524592277002085380f100a03452000884000018004650182980422100c8100210004034800016362901916219ba3e00285810484110000810188008a00148c108808200010104644011082500301a20082000806100a010012800818400018c2910020110420c0040083a016500008004410261a20000d00140084210860081105080030902a000474bd1909c041d00a4b80150122c6504014a423c0c1a48a68d29130739d22800d0976000c26000804a2a660c828f225eb18225101198a18281000000228000004140060025082019002480c101156c110881d02c261d2949400110a1010c00091040a4401201418744018d1180b4d4f822a52401664c4800035aa0714be8260121e1008031808000000404301b200020010100080482b04b4826a18692089020d33520a81c4d00972c216256464a48800a80524e120088f03b470e072058232a50900892b214e43c44829aa6080782393a20040153a2a0802b8000000218048000089d81a46b0422a17028005590c5e858290208200008002098820905c24022040a09e60f025ce94100048860001048c0cc028005008c1cb5916272a08040b72044020d0760002200880000620202248383ad00c02504d01a1de09483dc2c05905201805ae0e09220202300000880220003705820110276810082a72344d69c18805000a0198189040003089000414b9d207833c82810220121d048208c820008000208204a0d0bd184d5000a0742a2106b12c0dc880000900c20000000ea0082a2e54010022e4e20f00832aca0911e139426a48804852a620d027038716e07888024392500a8008929313523421a7480591c0a82566582048824b0c2b2096906a090080040400200026c06101000000080c6008043c240320be94702ad6000091933401252a20f959680c458c01170c14024011281044800184042844001494a5c321a05c088441b5440418092004c02085200300141000000a200000040a0c28cc4045220c6bd2278a098332a290080032180037485800a25ce70644a58b2892c181e21294010531a2405400e92805c101c84c5e9710002a04860008504408030842108014005800022c320411000800053402e0801001821044020044a18c00010c0800a400402804300800208022c06005208440113104040002080884189400288008c040800044109040d0a003e2ecc2344c04a363400009601000420040980422100ca0c0531000c0000108800251602804780e50820077224d1252515101240422000000a20872480010a31806a5800202006000a00000383e200c04f4011416d920a54802b9a270608b508424e6084c35685448b4110089c2195881a00020a60030a80051105000084268020ac18ceaa25882952070c3033480d07b8414982a320900006c0024088081040188808c08040020a00880005983c000a100012804005082060138040c0b8204a08b8b0d4480c8a026b1650f12904c42446f9a000408c820148002420a04081144081800000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x180012086044ca07021c00a002823400a800304a84014221010e083085080edd444461c0810100c62240d1000884642008005802b8b40b0700182480da1904468dc08480d0a40b9006000d4518080480080808a51b7a80004402020581e0c06100071010008a046414980028c40008081428120a0064d604538a245a09508080d4811287000dcc4220c009908d462f1d0004a10400079884c90a102a0449201504700100210702208c0a29ae22000400048084045c00000800b0000230a2544648400040a91c001d400502036000a1004000a50964e42080418001014102110614088022440d2121054808952000810cd00100502460808b610719c8030112540648540468c8de2409042020807f9184203012c401520a0807178c24010a480e4110c00400000ba181404550bf1a0200838648122064440c424aa20802110a01000090a84440090104304800b91034a10805290583904b4011048740400485000440c6144740c040610412409922844000006160110115002028022024888084f08010c14440420141f1026dad10340b88800001880464103da0001086014246002403200092060a08a4c2b08021020000844b10041ca021c5040d20a21630c9102180120211003020c090128960180076b0c2069004080b9050ab24421009138688040419104088012301f0810440ce04bc210024ba4b83400428040c5960988150a2504098400424c20910000649218403190081214425060515ead1208118d301a8424e4006068554189c210260025000b84dab031008050400a2716342d6a8c00d08438000108441040005432a3048801416c0c504114ba470341014201102012b11b08655583474003805130008710148810a002003410121080d0320410c44400dca061002b8020c0a1444015f0804902c44830101022a0c1800c9208e8012200810c0beaa60447b0c40922c8001184c108314a882088b0de0000080000d7002810281a0088184a99002800181020640a8520a2b850c0ea02050c1c0900100104100a41cb0404c0800830053404b8000100103aa300030931202004200c6a80241008a1020a00004e01c004b0430801aad081121a38a238848003900c8c020000f88420a520800410084f4840c002a8a20001404130818260c0025840c4c526148d0042960001102492140a002610200040305b81126a206742cd1240441050244d0862808401080b120093452811806c8c019250417246008e03d03920908053049432002c3901344704a28984094028012480048321208a0500a4120a4384c046340534422a088c0800351467a0d00c8036638208a0062000f1102019a2c964b19018040900a0c1810d403460400ac407848c000ce09010081a87e92e050823fd02408100121822a4acb002009060004e00000f0044384de08f1020a03004c88032824040e00007c00436240104402c13003080c14010000a1824902a100e84c480422000c203002489481208850b410880c8ab26240043817451a00084d1480b8b710906086a0901405b050a214c850660410da826402516b20121131881404172a40928a6368002c140c042da4c80200d40509a57818a02c802398a32202844043cec108403003022400480a0030900c018054000088803826212870388814091040422a0800810001840c08823b2091ed002d81181402e5041d0432893028364118081b284200b09888ca0038c4ee081045008c12a4210408200111a808005c82031018522000040070081691940182c9c90501a5c800287100900812c09084800410862026a80303019584264c4c251784422148908080445c8aa80000000000000000000000000),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x800006a12910485061f2b02360410010d60a81420052080c44022804792c0288242010206ae1a02ac0a4b022484080a04c220a6444088a8d9010210d042842010008021441810008b001501024106a8444300811540000208141023684880d08a2010280c2c00401082c00e3001120c60fb20548a240802044083409222a8471c0381088852c4c8083b05010013a6012262102b83420222081c221b114018038104208180842d4027d9a04a608006007b884061ba4e28004108810810206200a08720a412210841010309104a42812b0430c521106840180203816000a25003508082804081031548404012128a3880015100a059040602450d06e1028a44840100258001414900079011460c700404090020026160811112a2282848216210000000a07021320304090208bc708888228222c200a100043414003a020e1b800104802203144b44e65090164040a04008c51008050242d0a00288201a02ee00b13490488500102a8210209000d28083f022020405200c25c308983200404c31080d188040464c41047000a90e4880b3140291882214098042080ac0104409004d002040479010020b2805001a260840642a0201220280df0d121810014a0319270115ac01608385a688800103510402d096001a40c60971000996048c00400ad8d9e001000a2084268c5047102560a4200210c0140000e240a0528c05814a20441388a22120052a4920041824d40a044f000a09187c6022c46ab2d000980408586045082000006c010904d4d2a93a4204555032001088688009141020012401299a08960176c1c20440218000070600310042c88405810c42012104818002040021419498510202217838810090961ad03088900421094119402a05505c0007228c0080e1628504842168179240162304c0003d012a3500240000840004082641160008010c08402ba804881020025a0467c4044b0cc0cc11c98944200054764080c700220c221c00a22024a10800098050180084880101189426880218006c40680411e4400240ca11118938914610130b600060c0220e1a83103500001005600b8144040806c0110011e8b00a8009004ca80040460940200052480c21000c205197cc0c0840890c009081c0806b400408a44053089523ae208220612048512a400c900440044040446060f04e0801b400294c102256802021242010801a200b581400580c20882c08e20081a6000422004220200530ea0001002092241230203068c8024015848a0000030248d08810210f9a006680230319020902212230c3000020026b140000100491b909c089200c201002000e820092a284834800049040408800d10085622840002708089000a00b10b46524802024008200218a0460304c3203812c034029882292fa14803404800247058a021024024480204858204209800c2984001c2000020a022c40e100716500d0803006054550880ad208a01404322b04a49840042000302114c01a0c820508a4a2ea1801020100202e06010a20020704700a45a80400e04042206039e00d4c42805102008110205934c02004244120091a094d60040a0cbc30144008e7910406003a0941ba4428002644c0c0c12400b94006a03a1205830b00010823218088030900215c005094024909808223405c28920700a48c00480c2746540c111006c801802040460401168806840b14c702004803500a401a4aa882008a39190120062001c01810125831880401402000188601680801cc8e0020030805201033204002230000a2466bc1800010c080000180400120010d1604cc060422816d880040810001011088f4408602120e18c0480946924408944414006cf205e08404802948858218400ca44a889e410d5030000c405418487a909018044368010c0a1900064602d11481082201001807808000d00402024847040112c00b290c4128cc7aa00a00220482201120207240000a8060300e412587e91567de9ccc6841957681e4),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0xab024089c0502022403143010200c84034e8085632d00000091002822c28f10003c0400142102a124024841eac5001002c084013008502780300803911290800aa2040880006402820d081601d4c2248220900e0ad84c20008101621004c50118894d3052000e00008080cc2430002801e6c0028aa024d021102004b00d85189c01840408021124081822142700208c30284202820cc2108040206064001258e8834444a00401001c04506000251f4e045009842042040106288840406793801ac6ba22022019502000e00800080ac12790c00005200016c640442c048221202700200214865a03100d8202046814289002822248af0a00a8d81c80141120000608306129403444410a88008064812181a1030004248000708b433040422069002a00c1004a2214061a4109110220024000483404056a24d6143811200a00201dd0b4102910006640020404714800c0380445a3100017849865121040000103822131580904000038604414411268058b0400801882446a1013424144045d080220805210a1018012c021c400c426890200066452a01410819b0102422038002fb044030020813d800440a2c02a400425024404200101230008428c81072008959d5010013902098400500c2102d894011802d0218408b470900804c004898921890a8002414010211818c2c3000209389700c200425800122460450422046021070049814126a81040849e61009b10001001041180a410ca440a10a882450440268881481202202813e1000a10298001802013020401b8134c4442cb008401c20c502890042629000d2118008df0200041214800360c2230000011218b6004a60ba8a0080e103100424800448012052108e5208018808780b2033118251008042000680004328b4012118a0593110109104a1101051c062a440808c23103040098227422500011009a07000c35089216030483800802404273220288a224000083009692228520027220c330414800648010810b0c002632a0038500c0a820820a818050e002a6320018684084009300094106618227200250a224b480608000122288a022672101200800e09060342488561800702c804400052217220c8010604621c808112a301c504044290448404464d028c4240168a610000b0002000804520c46602680f0808c0082d38842502400910009210046043808028ae832900368c24400000602183600094241000207d8800c4358004a3210048a051821c0108061a11119640ec01020640200c000ca04280043e40a022024094088b2011051208a84281129841280c410400400046c80433c9081040ab2c140c90070420310221051031220000d21002180748e48200061a1ac0c420401412000a848c248c8900190080487168810c205a00c40148da04218050010c8204e4004051cd48802704098a10800624040021011205210012a01a2811000de508200601106fa000e022120406c40841402a51330002048b2118015c201a400c0428425008220085d1011412164042b11208c00801068d00b24411411030e000010480d464220e04000010424530c90f4000462d1100e01800947101020013100044a041685dc02002802440e1435922b50101609000120022044c8412c301422290041802a004b0221010661688700009210006042c0c24093008008a8411116014a4206083000024414009c0d8a80287a892220a0048a140b102020d804602d309420020072024220901a130131b4000250000184f241a8080008038002054c0220222eb1ac0064f30101088a304010210210c80510397c52000305101c00401002b111608b8d2400130302010084209820a0210a061882007214220c08124420081010c01c8c50d80690420442059202a8a001b3c00a00041219808080003800250659488c505190042340408002190da838040220922195c034085820a0130004881022a80084a444e0080600f2050806401081a0040051abc109201242a0421400101e000478a1a20200448000005a635080b96010984204061460122020501c881206a88ad9c60b17a4ffc97a3418e6d44),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x2ec20294000048d8ca81a4010112029b53c232001b24c00008000848820b7480008708032031004a380a38209385144415421014100200862301900860a4010400a49228884e01003821147c49000082212a5403142010160606108032849c03624058952018010c9508440460404204f98102ab0006000014e90058250a1810940007248209207203124082a0881118104e688009440208a41924000400021520300c2660ddc0412c480d4128904058905820a28012090440382204820ed00078a070840181600020e4d38c00116542044001c70184c41080a5008004816104c6a4a1a60224000161c0c40042c8e005050886a21911148a0020d802200c06928a4083404818401521046083082401ac6000280874904300322022d3a020a94290080800c80810c201030884840520060261d05b0920900120c259498a208020240004ad80028020e0a0028a9a8444900836840544a10a4c31400228324680081249008b446006312304004820470810201a5ca024860444804320281a88404000bf023010a8430090015b244802a18113085811a180c1002000045808a088902150c1c415014ae22c8320e80403001804880383044056000500c34048a409008390e62590a00420423405440089422891804b900790d0001090628202a004502c4102a280010892901a00c57200c60264010120539a100524240406850d2401012a18870110c6000038400a518411099860090094e0024107a044410001280a10c19401b806140300b8c20805916850002820310910084108210820985040807296b012114615100292011304481384240120a8880e40446281009234c20000a40034a10b88418a68024c3003880800013621057002212d449200240200043001609045044187239a0291c24230204892020044090d9802220a33008090835801120028b310283b4096a00310008200593202104000646241382481b241401604494800b002a4540243480416c0405418612c00810114c240700080f816230c840488c40c0a851a10888021a0048090820510c569300032410a04214101800f0046c022849012c91109026200c02800031d5400189e23c8c00155c60000a01802320484549a40490a201b1007800c041421028412600064b5184502084809002820088842c50a818118890109862340f8080070121944040801a430c150101b4100961201512a0068009491034014126c0920e41231300010420264d002080046002b4816e0a06668a0024400d60848080662822200cd848110020248902062121c4a02ce270c1105104834006100020120024915a42200750423640000808c00619200b28c108e84296001280102196248040a3110138088a82401210e40910644024a0045431442402b4a70081050c820842084108044a46020a00050b44d008218e806014300ec014c184280a4000411102f0412003948048030cc84410c528010e0000318440708c2a40401258509010121250042ce5024040132031902751802c04a4884000a2a0411a051002a020a30484000584f004e900c48a2148801150162102100284d03384e080481289016180500035011060e008900c0060100b82609a23a9405411c18542048882880d100042004180c2c40d086440c2a009124d400480610a8406207e80010108bc0a02610091103092029d2c02040071020900106246300311688049240800b1260a200146192842915012b608049110aca8a002838200a000da90001202008228c94d2182400402486d05c32030025010908860406184080980080804a14a8202e5a2022600610497080a00031ac012086083104254010c0901608128a4b01002200d82002894444c22b08850540389a1001181c34000122032c290b19043409000805280841190c071c001102153440018e59382000340c01087028f0005b82090220e0110482400a2820d048d01048a4158093a4101dd83321806025420001000024c1288201148008b39040c44088aa08124602702482092700014840828520d004b94000030006aa040cf902101031011085498400c02548d0123601c90a60084303034040214e0152a42208000491f14420e004039088a249280104012830804c0621080200414042154111450e4820e380e290046026008708000976820810800080001926c002621e56ca024404012c0a98d89000014a021ba0258a17651dede0cc1edee29ba1468),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x120426e4a8088409810250042504384090480120c9454184648804842b008416218400128ba0010508620204209124f0b08306000092408526390113009409a065411020901088a72d090200911011004214a120002010c4245648082092a914c0858214201110502600ab02c005c00c70a42a5801480828000618c1020e211818b2001a121b50004aa010848012c2296399021810204006180818040c0c41303000002999440000686045281198ce8120c099a4c210420020024822320d080b5304265a7020d002011081410087010520a4011622681122c000109a90011310110a5027a0118048840911028c228701500441a04e439408003106a0240848083bc4b29000020b90c080101680a0940096267040080214c210401c739020451390001c432082001aa2008b98900244b14a5416100a4014801280428180080a4090021404a4408255af000aa402c05000f200a000808866141c1b0b0282a2881d20100040200082ad063ab0480a0400106005002496146125286012890251e0051848a801a08488002282802e680004711058090241499449500240ad100028a2012441001192f0209040a22c88182132c004410008121b62484144081804930140690a01009480080816494560509202109006491808417642803036002014c158a51014002325100a154d0089d002111000290900b6600125c10254904070800b142a1d8023942038005000062a0c02d4570104584418a20002204229b4200238510ca24042020825a20084198280241940c1415a81a82a0c002040821098c811006801202231888158d04901101a7630200002172b0a524804006084800211a22404a2050a5104280406e1098650110c6311009162100a044102080117000518218d23c100e64082000a820461888e32a800401322218441238046c6412200407821170101020203908001b0a008855ac00a2c4228002600262420082aca3000224c7115002843000290460422379840a03a2228018200422001c44a082000190545c68c2000091848a980a00830896200a1100822430c11608100c09c721a31018312c0844000430510974200011034230426440022b4e20420d50448686601d04003080220841500820a0981d21898011420841222c90811000f98004c000a0808030203427087920822ec0460420810c1032030228212130885060406802ae04058201908060c001c204a38f06582008109809002000e11d1209122801480a0410340020883310209861050021102014cb086488098a0066181c20008140093617000b018100c0112049048a8e09026100029412cb014082aa8006884a017ca10048250105240006028318d08111624499892881102040581a6b0c7c845000020080001820e041738a0a0401018308a800844308c9212006f000944121304810404c200814b1001202b588420002e501100cc40151422241000143c6020a0c18153080420e08b40c4c00f02206511011170201081211001a800190182ad10005680222c1528c414d12040200240748b3030050640c400c17020a08069651430c142085408089e36004e22006320169100052011800060085240f42ea06d501a40010005100c204030243c0f060210188a03cc0082689000102785f08c01c1020000c912003008b832281661d960d20040800000a01b410002712035a80004a4153012008024018c0220884810946240418001a6e1020b0001500c08201a70d1804d01ec00120c1ca161180012300581c05810301b10580b404493420580134822000c00a42a80181152a0a081121420401407322204350340c01807080140880c34808a804009296034240e05c0d04c642a00006414019040044622aa402305c440050109ed0149001840600021002b5c0240120c900802690088b6a00014ee880052002294d0246200040421b1144520a024d20099420048520003ca22872040009c00e8080c8844452640d028000040630d4a04061f0090884840c88802230140882121602300404a5174140180246000545224080251030808a4600181670111089f81a306c02400400002081e1083132023726800108024c8c492e2c0000040841c080442002420d02c06914848a0065500019132204813009019a0024740820038082780061581d0401440d038009c021132190120480882700026d9260380108431f180c0000020323882f12040d1a0016328204028421010cf0864002500c005113803010421640341c0089d10004c000890d2208384040708013342c68c08c02442049408353062960c1600081410420848028922c09c6210c0600980100200057c142000298520a80204ea0c4a08582b7003e80409002401801a8030428408406d65002901602300600c2018c04c22882a85402a089c1022200046005084048b1021400b08034400a046c5415580212a27600020720100a292200200021508420b04425c055021411402e004148108a5016946015144200300b48430159018402c901040640202112c280c080a2526004814662801300488c0562800488696294210a1920200421a122040c89d078081020e1203070608408410120969e01ca815004228000e0019000280211d501140365047c040e0030401000020b0184001043209840c668768041888d1408158102a05800c821a805082382a86204c4444820021cc040904c82091108001406030400005f161b2e2204840a02081c20a4e02583607100c08103010200110003137508100621200f6520221000114201443445005015f042103b0068d5f663be69680e8fe96982399054e8),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x804b80108420020a804099300822220aca0914220a1374208ada010d04940291846024000442893061020030222001c29949020080061803015304420c00461a0a2008b8002340226826a2211800081300844abcc2021508155010c12a9846084818401200200042231005860000b412818b70694b4424e148908892960029442708014014a80680a0640008004940420c048cc101c0a00204038309a289131c1eb09a200602314090444c211280019602088c01940291004808010832a04c820200ea0060027a088000b4180cb1000a80410cc00692082006806c204145720d053c0b0434048400422430928402450640c00d0c08141401cc3000ae01042202488102460083003e0eb2040394030030034511244e07021c0688a39a72a400888101a8001cc512754608541c98011200134a60c15401140448c0c201400169132c008c48020009244004087c188004020a89004a408245245238096618044a20a0416a081c4232910eb0000a60a03015e1f80434be400018082014a381c50319142152c0c1c0a6c0000c1080320101ab92090a12808090080145052b02208a0813b510c7410490a821254500240310422082901000582800b03930240440a0164b0008002a80038220626452083204105104cab48121a41900b34a0403404d91244c9238ad0408458a10280008c9009104c0e80d088b60124c9ba500a0689d2140d2942f6118128010084148204a047a12000e0098818c419020100044677c020210018307004844200448000849400204800010003281104f2218152b38104200080a3010058961860402201326e22484b221925c1160800040a22018e8040282240280100405607120c982014681868a0008959208520394a90800000012600c506222c25330400e8927024c820526880040028091881104ec80130203007c72101c4026b00088a242087ca0641016020042a400330310c0ac38008400380104080482514082008300833884501c04610140a941400200904440b80288c002d400010d0605c00090000238c4248a06c8a40020034e504882ba15800902495895c1c41a504040080327025600d00008402204052904080468200010828a86047061594a43018229412001ea416a2388082a03414910c29648406a5821909e80005240440060440025081bb1832000c94041003004004105110404802088c624f8050824402cc873c4020048200790398119601e1a0221000804e0829048602e400a32001d0f22340504ce0be00009640402a024158a95b0410d0848c14610041040c05e700098229a084482088222084040c9140088292001484c0006000a00e01a2180a7410800d0050aa4340802a4480c120081442888232000a0080c3a82402020118c3807104c00985020004368c1804805401040814005008203004008420215d350503a14300040125028082ac815104112c001120000542000084120e5521280e41080e0c20610a810d69401030704a46a081e2454c231064194003100419d2404f0204e2a102000a002453119a802a3d50501362d80265ca8b492830924000b2c9484802280a04800391378020040d00a132764718c418c143018c1a30714900211628890a84a0009c800d91840aaa01f290821a44160963829811021a01208e1482400c33898be00258c0e5050200304a800008040808a080b44185900a84400109888104001c1c3201198b03834a855040041608470b000ac0068c010018940a21040002110319d404150005188cf0d8a288880a120626a4d61080488c424824060036e439021322006005480d0470001100000c19a4c2186610544c500218000c140882409803480481a0ac2d48414b181152a011065004a81010503ca099017a007c04699222048068ad02010c84248004214200021a006117511a0014000460af8c628020001eef40816a08190540830844116e320ad4508032060cc38180207a050d10c8a25424118884072b8012401138406e04b4a10394030083202080485021dd2040030808890185c0200e0130119cc40869407453238810124d10000081100824294801406983821ea23156d4d50000008840000668581c8c321200007263502911a0c82783111504910100708200c520e00800024019a2603a03246c3f0450540cca40470009580c00522a8c100868604325ae5018801d500816a001b874208302063467c005568000102c4e308801907089a300a2644339012000180005e4608002140949708001908130000411680205040890e0848c8019029601084438423c01042c0120a0032061805005004a94904da500348880000281010823802403cd002ac720022c00c2a63066c24161824081a56030d451600802d8a0800050293c4200200048c804550602882ce45ae0f0206908c400040c8c04c0448d20401088a84000c10080183864008992d58d21680101084000a022900100e264020401690909009040a31a1404000d82024023648b503a040a7128380800120b11b0948a5c0289aa042a0286420958809a0880952220001829802c04858e2100200228280925002c40806500224c611000091404020408900886a000a02886441003eac0401842e19025630c810114e318c708060d04076942140808106826112a568c20a2981e040c8300228804000004b00a2162710090384d28e0040124e975000046601b1118204811b0240a0c89c3546c43001a844e032c04a468510b00c800a12c11840845068600091404000a0254c0c088a4140701503adb58496b004400219402301088148a00f0250000284080242012c3320c604a002618249b243661ec828200100f08943a4044018180800281040085036d3c485b49808310011335404442000c404a06099514320c60062c031010ca2cc844485e100040897c108290491f0700b08cc80480808481084012820a5c4120004d181040dd228ca04c5032641803d00340000000000000000000000000000000000),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x1e7bc2ab6c0d1a0b1606daa87bcfb11988d550f79f623311be7bc2ab6c0d1a0b1606ded81a34162c0db550f79f623311be7bc2aac466237cf78556d81a34162c0db550f79e2c581b6aa1ef3ec466237cf78556d81a34f9ef0aadb034682c581b6aa1ef3ec466235543de7d88cc46f9ef0aadb034682c581b5b6068d058b036d543de7d88cc46f9ef0abb11988df3de155b6068d058b036d543de70b1606daa87bcfb11988df3de155b6068d3e7bc2ab6c0d1a0b1606daa87bcfb11988f550f79f623311be7bc2ab6c0d1a0b1606d6d81a34162c0db550f79f623311be7bc2aec466237cf78556d81a34162c0db550f7982c581b6aa1ef3ec466237cf78556d81a36f9ef0aadb034682c581b6aa1ef3ec46622d543de7d88cc46f9ef0aadb034682c581b5b6068d058b036d543de7d88cc46f9ef0afb11988df3de155b6068d058b036d543de60b1606daa87bcfb11988df3de155b6068dbe7bc2ab6c0d1a0b1606daa87bcfb11988b550f79f623311be7bc2ab6c0d1a0b1606d6d81a34162c0db550f79f623311be7bc2bec466237cf78556d81a34162c0db550f7882c581b6aa1ef3ec466237cf78556d81a36f9ef0aadb034682c581b6aa1ef3ec46626d543de7d88cc46f9ef0aadb034682c58195b6068d058b036d543de7d88cc46f9ef0afb11988df3de155b6068d058b036d543dea0b1606daa87bcfb11988df3de155b60689be7bc2ab6c0d1a0b1606daa87bcfb11989b550f79f623311be7bc2ab6c0d1a0b160756d81a34162c0db550f79f623311be7bc23ec466237cf78556d81a34162c0db550f7e82c581b6aa1ef3ec466237cf78556d81a06f9ef0aadb034682c581b6aa1ef3ec46636d543de7d88cc46f9ef0aadb034682c58155b6068d058b036d543de7d88cc46f9ef0cfb11988df3de155b6068d058b036d543dda0b1606daa87bcfb11988df3de155b60691be7bc2ab6c0d1a0b1606daa87bcfb1198db550f79f623311be7bc2ab6c0d1a0b160556d81a34162c0db550f79f623311be7bc33ec466237cf78556d81a34162c0db550f6682c581b6aa1ef3ec466237cf78556d81a46f9ef0aadb034682c581b6aa1ef3ec46636d543de7d88cc46f9ef0aadb034682c58155b6068d058b036d543de7d88cc46f9ef1cfb11988df3de155b6068d058b036d543d1a0b1606daa87bcfb11988df3de155b60691be7bc2ab6c0d1a0b1606daa87bcfb1198db550f79f623311be7bc2ab6c0d1a0b160556d81a34162c0db550f79f623311be7bcf3ec466237cf78556d81a34162c0db550f4682c581b6aa1ef3ec466237cf78556d81846f9ef0aadb034682c581b6aa1ef3ec46636d543de7d88cc46f9ef0aadb034682c58155b6068d058b036d543de7d88cc46f9ef3cfb11988df3de155b6068d058b036d543d1a0b1606daa87bcfb11988df3de155b60711be7bc2ab6c0d1a0b1606daa87bcfb1190db550f79f623311be7bc2ab6c0d1a0b160556d81a34162c0db550f79f623311be7bef3ec466237cf78556d81a34162c0db550f4682c581b6aa1ef3ec466237cf78556d81c46f9ef0aadb034682c581b6aa1ef3ec46036d543de7d88cc46f9ef0aadb034682c5a155b6068d058b036d543de7d88cc46f9efbcfb11988df3de155b6068d058b036d543d1a0b1606daa87bcfb11988df3de155b60311be7bc2ab6c0d1a0b1606daa87bcfb1180db550f79f623311be7bc2ab6c0d1a0b178556d81a34162c0db550f79f623311be7bef3ec466237cf78556d81a34162c0db550b4682c581b6aa1ef3ec466237cf78556d80c46f9ef0aadb034682c581b6aa1ef3ec47036d543de7d88cc46f9ef0aadb034682c5e155b6068d058b036d543de7d88cc46f9efbcfb11988df3de155b6068d058b036d540d1a0b1606daa87bcfb11988df3de155b61311be7bc2ab6c0d1a0b1606daa87bcfb11c0db550f79f623311be7bc2ab6c0d1a0b178556d81a34162c0db550f79f623311be79ef3ec466237cf78556d81a34162c0db55034682c581b6aa1ef3ec466237cf78556d8cc46f9ef0aadb034682c581b6aa1ef3ec43036d543de7d88cc46f9ef0aadb034682c5e155b6068d058b036d543de7d88cc46f9e7bcfb11988df3de155b6068d058b036d540d1a0b1606daa87bcfb11988df3de155b63311be7bc2ab6c0d1a0b1606daa87bcfb12c0db550f79f623311be7bc2ab6c0d1a0b178556d81a34162c0db550f79f623311be71ef3ec466237cf78556d81a34162c0db55034682c581b6aa1ef3ec466237cf78556d8cc46f9ef0aadb034682c581b6aa1ef3ec4b036d543de7d88cc46f9ef0aadb034682cde155b6068d058b036d543de7d88cc46f987bcfb11988df3de155b6068d058b036d540d1a0b1606daa87bcfb11988df3de155b63311be7bc2ab6c0d1a0b1606daa87bcfb12c0db550f79f623311be7bc2ab6c0d1a0b778556d81a34162c0db550f79f623311be61ef3ec466237cf78556d81a34162c0db55034682c581b6aa1ef3ec466237cf78556d8cc46f9ef0aadb034682c581b6aa1ef3ec0b036d543de7d88cc46f9ef0aadb034682fde155b6068d058b036d543de7d88cc46f887bcfb11988df3de155b6068d058b036d5c0d1a0b1606daa87bcfb11988df3de155b23311be7bc2ab6c0d1a0b1606daa87bcfb22c0db550f79f623311be7bc2ab6c0d1a0af78556d81a34162c0db550f79f623311bea1ef3ec466237cf78556d81a34162c0db53034682c581b6aa1ef3ec466237cf78556c8cc46f9ef0aadb034682c581b6aa1ef3ed8b036d543de7d88cc46f9ef0aadb0346823de155b6068d058b036d543de7d88cc46fa87bcfb11988df3de155b6068d058b036d6c0d1a0b1606daa87bcfb11988df3de155a23311be7bc2ab6c0d1a0b1606daa87bcfb62c0db550f79f623311be7bc2ab6c0d1a0cf78556d81a34162c0db550f79f623311bea1ef3ec466237cf78556d81a34162c0db5b034682c581b6aa1ef3ec466237cf7855688cc46f9ef0aadb034682c581b6aa1ef3ed8b036d543de7d88cc46f9ef0aadb0346833de155b6068d058b036d543de7d88cc46ea87bcfb11988df3de155b6068d058b036d6c0d1a0b1606daa87bcfb11988df3de155e23311be7bc2ab6c0d1a0b1606daa87bcf962c0db550f79f623311be7bc2ab6c0d1a1cf78556d81a34162c0db550f79f623311baa1ef3ec466237cf78556d81a34162c0db5b034682c581b6aa1ef3ec466237cf7855588cc46f9ef0aadb034682c581b6aa1ef3e58b036d543de7d88cc46f9ef0aadb03468)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38335) 3528 1490 35760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38497Form9

namespace FusedCofactor38497Form119
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1277281366 (-10175) 37128 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 1277281366 1490 35760 (-10175) 37128 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10175) 37128 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,6,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10175) 37128 1490 35760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38497Form119

namespace FusedCofactor38497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1277281366) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38497^2) : False := by
  apply PowerfulCofactorCharts.exclude 38497 1277281366 197 [(-38335,3528),(-10175,37128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor38497Form9.verified
  · exact FusedCofactor38497Form119.verified
end FusedCofactor38497

namespace FusedCofactor38537Form11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1276397365 (-38295) 4312 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 1276397365 1490 35760 (-38295) 4312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38295) 4312 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38295) 4312 1490 35760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38537Form11

namespace FusedCofactor38537Form76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1276397365 (-26985) 27512 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 1276397365 1490 35760 (-26985) 27512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26985) 27512 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26985) 27512 1490 35760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38537Form76

namespace FusedCofactor38537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1276397365) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38537^2) : False := by
  apply PowerfulCofactorCharts.exclude 38537 1276397365 197 [(-38295,4312),(-26985,27512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor38537Form11.verified
  · exact FusedCofactor38537Form76.verified
end FusedCofactor38537

namespace FusedCofactor38561Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1275867698 (-18561) 33800 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 1275867698 1490 35760 (-18561) 33800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-18561) 33800 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,7,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x188a000045c5080022022048048808104901304200a8a2080a021440305001601012049ca00010110808888400908012004300202600300128004800620003012860a818c00c0800000306088404002100018c58008034202184290282c80020015221148700050210842804903878000080403a58001242080800221002250081800c01100401401c9420a810500420230020a014054090110002200800331320e0106180001400000846184410048102810409000120822044008b4242001248200004860a008822810404898014a009500020023d008000000003564002400036000080003600012001356000000000805e2002000548029401c8901040a20880203090000209240061216880110220804000481040a0409004110c31080000940000c304038260660008022000442481501402820062021005040a82149401401004401800c08052200422000a082124000d2e010080000f0e04900a10842050007094422540020009a0a04a10c2021600800c18c000420010108830600000081801cc0a830a406000210009000a40060032020061002400848010888808440404029c902404034005060114202808228a80210640490400089009022022004851d10000288c008ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0x19418200496084840c9400501410a31f0000ca48036284c8400710e14502000518230e74282011808480094c2a01219006420b8200448824c21422001a6b230404080c401638100081881cd4f100400083011b0be18c000550b832000c2084061100509c48850300100498339408950944c0246201082c3180a82404805907190a210808311061081a0809094a0a55a802418088547004180015094216c4007100c2917401910104101490a12aaa0008c0bc1520014e3100080004131281fc620182b0c70140310800b80c40104198889885822005208204e24cb5121046034a001020111e024814e000a5b040113028a200d0430a028054124a0130205003a422204c5808a0c08800a3509a0220c804d82248120d241000688a9c80243006064290581508188004022b017602164e60005834016480420e520110428c2c01430110c0b130c041041b31264100202260320a82940a19204108450485202001f818252a090260040343502005144419080d11000082814ad8071c0884010700189a1288028b0200129549196002320882506802283a005c0f1008048575800880c02049342c144d047000200832006325024e0010c0c12300802c20d412c2480a4a2801801c108024e401431a4100b0081c014b01cc2004086409150f42100814421c86e0120100910b122540101590288410510282b1c3140020492c614880b3024000d1510021691002bb0280891240220483910285100b2900200c205801b25c32c000041d04c60c00000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0x3071a520081840400002500b509441904044a081d00005910120020880c11a0804d110610880069611000a210104ca0c081518200788209498d3040404da20420404828d08181e0c4060800060202189e0180c040002216443009672805ac040a5120018890f046005000c23e3d0609620040fdc2c00c00491049688448025100aa62028064062038842010a010429400dc906207a0a554005a1002140240a40a0c81601881205008415400034200da08079300b10128814a91500da228411c152648d2211cd134433200112b84080a014048c1000034e0a2205012800a00708e07540559003f2481022400420004e5597084d00820da203914040090902212048032324a02041321000d423800824e9c2a811c12001484220540c0f480d1100002a395c4900e43100aa251724e425280482d806840f113108800134c0122032200201280700d4410a06400d2400994006922a4002c0193488bc812011138a200200442560e03241b03220c9761250088672180882100f518280d00800180a851cc860e483023284284020218410c190c06838350510185942841500c16d6940504cd4018206800c40148140100f21020802a00088510d62044042216093a7838400a601c88001d88e0d40017b11826860e8c083088d50418420100040c3a65c06092b9020215811131431528e212510240c26208010f40300161811202108200492060021980609c26e632000d04878610c4001127660340614c480842593a24ad42222040c849e1108b8845007109520304088801384041284a5d48050862a45510422253a189a80a2c0ba004899410b0d06322025c908f8308363c0a80c821021644d638a4110e6008106a800000000000000000),
      (73,35,5,3,0x1eb22c742790b8d135f,0x7c144746b1101a703985d48044a60fc407b1a0cdaf053704206684da047eec18000ea691b142294a421008b2210b801c16511f4a24496b17088000d0a10244685100042f771f3480f2280823723f3a083c9940c4012132c6130481221044ca1d4320141011fa882256084d24ca6c9924050420a1198809c06740901208080a31c118e403802a2050428ec0ea828824013fc72211860a000511c298ab92a2102103ed61a1bc00a2b80466586aa6c6281e048280492041c0d001069582300730898902c204049c118054b05b04104719e80f4e40755938920929264ee0d69259331d20030d1610724184a0a46004209aa10036f9281ec1d0d600250564003242898004294c00b860d04054026252150c800951304f0a90000a13402930171c001593baa91aa84180075820c40522410108c0d0ad0231a02282766684688283d4d19152eb398b00e201ac0238068ce6ba544c595e0a08b10b33720a282c6205a8581884041225011820d7000c10a8c4aaee4d4001c74065a0164280004a879064548009854252320150105830e80194a1000c8a12600135052003584c1bc0a4fb60042ac829003128290c12704341860025c664d24b583b9324a48248e4d570139780bcc7104106d069d00c41c901021a048c886700620d4b0400581c1024900a0903c0a30b2ab0d33100ea2801ec2c35be0420422a4eacca1c450002830c42251fe401208a0ab81b8b105022a00e0138c41c62808082404817301c808cc42821050124c9929925908352208afc5041402615c2991042240906431a6424011810c9e082e7e2762080a2780967c777a1000451b1120428580008874634912297c45341c00ec4226880421294a2144c4b2b8000c1bbf102d90b3021076507ad982c6f011f832910095d0ce072c0446b171141f3eb22c742790b8d135e),
      (79,28,5,3,0x130b409e755186fd2f37,0x4813118401011842e018904081a509036a1000a04004218546100f861040c1029a22408144112252a0c42a9000c408110a0a1080003aa40b409118020018462310824d2016007001880c41c4860618402004440988995148a1046c08503004c4c122000016066464040c0e8c024c0122c800208085e449344080024809344a808084200209689214048f0342405101118ca504040800bd08200b404a00f1c40c02d0040208a00e88b02024a088909830224496108091840005a1c02100183c58284093020518c006020314c4886060080008013c003e34381420424600608428d304300412502001240cfa48081502a018030058120e5061053092884822200430301400a81c4844e2022a2060920488000c206b8cc400a61810108602850085b02c32089109000901cff308000086018100006288004d7300402e8038250030004407245c81501200702204512a203100a8402c40280512d220658024a0069046024844b210231486011840409841140108e200e90142010040023010c7b94c8021080021c2855211488400481039008213a43249c8780820340a040a0501021509241004a140b0604002aa02c802a105d8001144023a0062aa222224081224389680081680110000ac00188d1523228218012c3ba20c2000209088800c866405203182811108a44482016a088411048690408a0820d2401c2102130700410c42c400e220d14460068a80280d2009182a024442030bd20090801bd0002110640400142843040a32e00e0606019500828034c0d05090200a4416214880001409e28108044b5a00206091c520845005248102400c0c50712421848001705f5505a0408000000e02a05550020437108a8294044840022a305000980b249252248000c80d48041b82080da820039088380401c0405c01431108098482221700068002d82033006181029c010220444890822cd212031c0010500200fc02740a3491480a04124c20098a600802014042188e181a450481a00c05091061200010e141604c00e0eb4210012b30800188424400c0420cd004998a088081280ab2a0882c25006cf4bf618aae7902d0c8),
      (83,64,5,3,0x26873a80b1372fea31e9b,0xb2d082064092002b004140042061d0000c4aa0417022f0aa641100a1400841432d10410198308001607c0081439ac040120004a109a288204001800057a42c821018509410a026051202880000ec908421626024438008a4988021830c4a013c0808c0900aa290484412a128289150c000390c0809008b41d1300485209800c126981140019183124003044444815024425f429041202000310c20001440811065a3105000baa10892988009958030204500022121841a682b10008040c0bac80011280270919004088800a90e0ac018a260a0211a821010c0140a0861608123802845024841204085026e24c080301800212c732302812101080144a1c89b9a0000205d4a02018a38860810004810a1444e010bf0019001050710ab040081e0601820005430b011006ea98024028a1821230897408102c24405002040804e1195b6014024220143002f8808041d0044101108a0aca1c094001243e12101100c61503449204088002d0828402740104a30080b31c0291004801282490a9a0c158804c64408051808204b8804225300d80400ec082203014a060020180179d32100428064007048448dc943142806203003010b0004068c801a80218d8104084014801c0c04122b4d243e4d44009c2030000402009001a1b08290c004a805006128c8408a08a1120c00811464060904286c82000c052c4104a621a0c448500c05a0244ab0404020f88101002600303908a348800126912c04aa08008000490290212c4011551928c500298242040890c01812120940222010c303411408960160902084068504f061a0140002252400a003c2304040890a0621816604820104282422b4037011933010820901441004e804410046c122303084c082286084444102034c1604208c089dc10020c41c2440409054801602aa0612c42c00a00d401090e0e4002388010a1444c903045e080a20080604c020c281094a24d8040f0441002423100f080108c024166400496d08c4810210400f8218aa6204044045a40108061a1224c0680440c8001cc7054011082400021500e6c12280014092440067000b20100101946940b182010008088a1c2aa409410210d04446215cc040241bc114460c9001080340aa2117005888c2128000038010025b42780408004420125000688c01144964e03c4012201c80a01c820000000000000000000000),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x49841220708a0a001d823d261072040041a9a00742b8913b410108108008c4000201a720e205410a8c0222a42c51e000e0030e00a10cc4b0604151642848004010024512401885042140000802c08073256900170302264c0306420840896a19c884a105942e40552200803d280823a024440460c514ac34093248250004084440c504031800010800e0a20202149e080640c9040000503004422c0200100205400252a22320409a8007c143064f18680003a83611250800e41a0819216205a4a920300c2210904d8a0010b01480a010022b4010640117ac822444610302a10406592112e0845c1291198089262c0688042582960904981ea40018000210018018012c488008040290a404008c4000c4d410518edaa100020042108820bf00310142281015042210438008010d84029410480c02022800040024058482c062040a1001020882620203028644080400490271008106028001a01a593a80a00f7400440142410010231244020100f140513a0945a2406104e092008c01003110003a00c40c030501280653049130c10829e840180e01000aae200200203300008040134222cc1001432368a2a02909c048008e420d0c080a40c5539412228000c261096610008050202a4024080dac50c320c0c1802801044d520050410038307000181249a503348a0525028966052c9240c0007070e00410500255910400a0041818261851ad80812012a4205008004334843218000822414e55181280818582138800901c84a02a28b6261480419a221640100800066020020023aa80040380c0109ca084186449065300a4051601811802e00044600401800248390430122d1482e4541478040201124620400410140110017780280ae4d2c12c000a03040804720490010081130a0602023208820400428102301a090d0120010000a202018090414a010d8400800e104221054040a214046007e8208842100200002adb8c504159180011880301284a0100800891a400c00c00420000c0012bc0c904034a0d21008b01a324880cc44a41d1083a4424d301042a060431112209af4401305016a200402809406840028590484221806024a92d023424c082c1380085244360ae0000b0c79306141f000ac91026222a5200150200400201a21100605000010498130083c9420202283800840000c601051811108100052082648161a94518310111202e2080a5e00802255013a14d0429089cc2b4881082130601932206074004b52670091a00800014210508c01245120040100090a1345410302919842803860038003c51a12a22018a84150238272c12000118800840840416e440ea17002cac100102704325e20dc00282887022410c924c3c46fd594a6afd88f0c8),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x5a80008411ab50620000c5008cd11a02000010042848d111004320a6104129821042900510941448427108212880808089289b40244700001e2b2e534220a4034180190720c00408c232300280d81612785e871300601244826424102401254060060001c002b81c40260815c010411010fb4622832e0c87c84044144440902301302a0888a1810a93042801440850202841319f5820130308007a6e04cb01c30be008ab300a94d28044ba10a8ab6221b2914402410805800249040492098d040b044069685e80182607ea3a022000ad0800020a54200089b950241c34140add44901a2a8a2802422402c26a0068355bec2500858fd2880b1b400603c2924602840482c406260420306026484190a800ed883902f8249100d808403118c1420403300808182021291236122042404202c16050554ef20b2a0049680020178412c00006585bc00033c280542360997d82201019041c9745465011080ecaa78004b3d320c0991811134d018120220580640581220880290d4020865020a02984184026800ce40004628600118528408428060a051aef3206f71002025000d9a00927000071200606080888131440102020a2a18891121850680148a49e195c1c41290c20d401e60266203316744000112f833321b7b041700908010e21038c88a3be29071980482d140c011302006cabdc3ca29804501f5443b81220934800014410ab28d538828400000f020b100c020412811e040205639931801102271a21460aada43006a0d0423bb00208359610904492048006025802ca0068009c520018040283c0407070101e0a0100c00251c800b0029a00d203000902491048434d6082006ee210582b00612daa831422c72204400c64ce35020103c40a410201804682078000010a08e558a6a84114000096482240ee1157c05100ca29e1dea9b0020644018145a0900cc704a3ee28898e04238400848074106f6c26660fa44000117346602332033c01582184a411c1d4c3c9289400b050c244488c2a2820204011464088808303002470000724802cd800520200477b0267bac5028300a10810a50c40030a31000139800b2010c10ca028205308201584a00882240d01300d0220240c05964440c4c818265e69000f2a9b80844053151749c104c040220df4c83621500a1e60001ed0d300001a410f402000b49002a6827b955050341a0210121022436244a42020c080806601021418c4601080d8044920fa04e08db800a84c1093203060210323011a09010a03124a1e030016c6808a5f8d080521bed560b002b21a01221200a28aa2c04915da814161c12054ec8800215282000085a8002202e2bf0320c00bd0b4b0110681058c8249010492000d00841201144a6c2236a8a842e9100a594a8066a8803e861c069903b2f00086064020d7cc6410a02050811400a1064a840c288882a06406204811114110109f0983a60a2316f8404410401d40832011c0ea001c00030030152401204121320912403006470bd0f24340d80a006262188100182704c00c160128221653a6a3c00007112016c8a488080808a42084721091414845004a10420ca4104328261004445890a10040000202c45988051800023056ac4108000ad0000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0xc0811440810282120009402098810002cfb11211904a4785346b2028980915868e8829020e818100e4030208500100a4000428001e0cd0000880282001008188088c01040808812001b000048262a0c9410ef0580966061870254a08d22ab98c1a8200b210800050445000a860032820002c08d4c21c880441689150b5619083392108568830722cea00952824db41440179018023e0e000002800300202000d2b00c628400092708228000002210124045452524592277002085380f100a03452000884000018004650182980422100c8100210004034800016362901916219ba3e00285810484110000810188008a00148c108808200010104644011082500301a20082000806100a010012800818400018c2910020110420c0040083a016500008004410261a20000d00140084210860081105080030902a000474bd1909c041d00a4b80150122c6504014a423c0c1a48a68d29130739d22800d0976000c26000804a2a660c828f225eb18225101198a18281000000228000004140060025082019002480c101156c110881d02c261d2949400110a1010c00091040a4401201418744018d1180b4d4f822a52401664c4800035aa0714be8260121e1008031808000000404301b200020010100080482b04b4826a18692089020d33520a81c4d00972c216256464a48800a80524e120088f03b470e072058232a50900892b214e43c44829aa6080782393a20040153a2a0802b8000000218048000089d81a46b0422a17028005590c5e858290208200008002098820905c24022040a09e60f025ce94100048860001048c0cc028005008c1cb5916272a08040b72044020d0760002200880000620202248383ad00c02504d01a1de09483dc2c05905201805ae0e09220202300000880220003705820110276810082a72344d69c18805000a0198189040003089000414b9d207833c82810220121d048208c820008000208204a0d0bd184d5000a0742a2106b12c0dc880000900c20000000ea0082a2e54010022e4e20f00832aca0911e139426a48804852a620d027038716e07888024392500a8008929313523421a7480591c0a82566582048824b0c2b2096906a090080040400200026c06101000000080c6008043c240320be94702ad6000091933401252a20f959680c458c01170c14024011281044800184042844001494a5c321a05c088441b5440418092004c02085200300141000000a200000040a0c28cc4045220c6bd2278a098332a290080032180037485800a25ce70644a58b2892c181e21294010531a2405400e92805c101c84c5e9710002a04860008504408030842108014005800022c320411000800053402e0801001821044020044a18c00010c0800a400402804300800208022c06005208440113104040002080884189400288008c040800044109040d0a003e2ecc2344c04a363400009601000420040980422100ca0c0531000c0000108800251602804780e50820077224d1252515101240422000000a20872480010a31806a5800202006000a00000383e200c04f4011416d920a54802b9a270608b508424e6084c35685448b4110089c2195881a00020a60030a80051105000084268020ac18ceaa25882952070c3033480d07b8414982a320900006c0024088081040188808c08040020a00880005983c000a100012804005082060138040c0b8204a08b8b0d4480c8a026b1650f12904c42446f9a000408c820148002420a04081144081800000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x108c0500422488021084a58c0410042508031082218a42c10484004785c00144218a0409cca08230200b0261902680085092048020240502d20503d551680020600a03215481170a8282310300601bc1003007e000022368101000f200400204d80249601492004812401800820590069082980c806a88c98809b20045106001b0080745024493a502480420b402022640225060391904281011f0109010421323c24040484e0800001455203028a25008015d4000251087405118602108904210000570c208a1000882482105148c0a93080440201184240229108e081041a2081600220e00428311101110818028022222436282200144c48c0d04b404000e3c508b2108000930288547234042908c0021d301108061032c90546083045c8505105024104004184a084a49418022404910094aa84418d1100007408851122048208030841080108300c2b052405550a2114092f800082100524e8220208811031110488ad880440402e8085468000802054020aac0a0413018060359008130181403014388a0c2a1c4460080007280020311708700600c04c818820c102160100200d1100e23806085080e449070840021230808426021682da110046001b0382050a54004203003a01440c02600392b105dc102005020320e848802101030203030308428b422006313aa100840000163251042d480c228801181050106a52a8598030200602d780008000001fd41260650c890ac202880049072080845087e5c08d3020900000b100405a0080068379258009890a57c424212a4006100c820a220308c0070810915840110811a1080026581cca00140211a1a30c804c004830c4904130896222240c68d0020c001582000819224c08302148d181830200082017102188504e0828ce280200123c410280052842328108c2080108c880620012c0ab242ce0684086801100640601811008c30c7f60020e0107005580016410e0006110840824206268a121000d09010884042704813040ec294c2081802004564008c81112146222280102400910a0400d0e3520412108e480102105828140a0148805000022185545655150400002602d08091a0540604400500ec621240a00010000804b8cd30920920a0004280509293500e035020034027809004e7016130004328078818084013e0203a0000e002406b2720420164640206a80030811004200d6129061003508421119b001031902060c50a051031c0a040114e28453e40301088047c0800150062541020064d23844119808003804020f000007e4809c8a44800c02c3b8340400518447010293517a210824200010522b0010cd2802c680605112068120090225228c020700050a0a0326b61016010ca00a00046905018f46c60980804812288820301008040c0402130f01a480948050840e624882232148a1a0101020c0234404108140832709100520040000140004fbbdc800843000083a9249200100092d104416203411005860c10ac6502401d5041104781224c206a8080102c0121120c01554115022c0d11880014010496b801c23900ac48ab08219e4000060a02094620c1700a61984010c104b00a08d4315d0102c300601264612000294020201130c88440222053120604850008095204081a2418131440279240026024004490101348800061491e201f252c42820012800027825838401849906140a10d2802030ca0702521249003811012a0150446001520a003508164051002004a0d2020829116601649808a103000c31212526000700040130425101ca81c007104a2c102444521a4011025132036040130010548242ac4850d469c7f16eea4269bda889701c68),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x1659110383020a09f0002880e3c420200068308948815200404002584804728118500119292fe90011a9942145dc41222180232280860002ce0004000886a800280c0c06808100118820110100048a228480040a180028100091880017800c829400008a5040c004800828043a80d422b2c920c0449808b00c454008102c2a82099cc071584e905140864cca18830154a226115921b2a22360384608c0050c09521692041096f237c81c10404204402508d862511954808d631018280200000020883403d8024194100c2b14381ca938cd010820100e28008238300440120020008928600948300014280083802802081864089a65d120006c802a5146089400242000440c261411003310004068008410004080061a481300808086000602218005000721203200997401004ef201e09c4081a9000350384028a010e00021a000124c33148242820c231d041012e504019441008034130243002000415488d7a83008842c35600080b1401880000000060362a0c41014c3c802111204434591b30c22c0541f00451565004146801119929868120a050402248001a0018002200051001004609010a1a108481315301c7003942112204c48450d1110cc21c2f816001492806c12c892601f53300808402891840eda25008015f090b822c08851852a68a814341b175808850430484140404020260109020602500190c082556ca1500c834962101010b3000f22010783ce2044c284f2a0291274200835297000949312149440b0c1a843d00e20a6178004a18509200812008a10990200020c002d802805e902a901c2c0425a868400010a110004ca0410004d2093481c300000000210b04a40010208930f1b1213010008b5720131d203c410aa0d901560129a920021012884903812868a024b7423c47005010010202300a200c098022200020020280088c0f28001b0004e4541941a0980fcc80083408ac8001c004455b362c06991300940822285140202009180004d80040000408010038130d002830032e0406ac01681090806380459e164a8c601060061123e1681c12c1481000004109204881009404a45044044008b00d4001114a80200046042000012a44642c4008200014dcb000810202b1d10fa400086c32910c0132093e128a0832c0a4a8404820582a00005026000400a88a4510448da109180c12b2488a9000282100920ca00a0450009024000204016602948402000022c014003038280000603042200a1801040ac00200210282418023110080804b03353258cd0404829a56098a01843410c008400000140100a44091080000894004b90480000000410210d4c30008093240400a10982081c0054048040008241a008118a0080280002302c200254b844435000d4091214462968131a4d8e4a041a209001341425120240620e002080000a2a84002283010142400005a2304084480100d01a11060780f36848110c222305004422006a401a014000d800142415c530403003002e104d3aa61442c288000080420010041186027608053c062404443c5804b070030c2000091210224400004c34720641e1c185886223101380184c062cb061c4c1081c8087212428ec640b6602b000682a0b190181440222102880025060811080221841469c4c040b196020447c01861864021e494004a04c0c630a55910cc0480000082110442841600650060008003045540b21bda1ce004ea20000500c4a030800004300822208400400001214c012d0900c80c0d818200010024002470088a0004a2024441181810080800028002900088005414c88a00809121864180091040001000c043030090159d1839084011a50c4d099029441029508045380f562618211005218aaec9709820a43005171085527981000a762d0008403a990404034006500008226000c086b400009400460008114014100846a84a814085c80101012fb0d1600020514980880220703042000000000000000000000000000000),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x1c4540054ca4808700819806f080280008a827502010030000204ca16548c4c410405209b60418406424c4911c822c2e2780082011001c10a44680e429249580d9c44000809a282000010020202308b0083a49122e540000d20a0004921e19c8084050082088808390224028605230481c1044a823500407625520400320d0980004004840c4a028830e480840000100445003102294188506e00506950150936402049001200112008005462082c4a21020000082524010a1c5011805e0000985814f0a1501c044a282400a48c10c11570806084884010c0aaf42014010801052041c8c24021030024203a0882c210008810024830100000426801041801b01034630320106189a51c004080d10956850403018054aa01cb684558449008231425124598803750c0800c604501144800e0100055202124080090020620540400061c0013260210c860514000c281b486484e0d006033200507525103a519c000152411880895345602301173c602100068061050226204002604ef2852d102425d88202b0e0282887081125400009001098a8000261880e016942285553400002806884c4b0880209004009352018022c05080300900026c0462000202a08c418206c001018745e100258d400b816044009ab43c000930824128e809c072243b054308206824a1828044505192200c80b40201a01080004019180ce80419204d001211f812108004219081008a20a109501802284020820a8100144207000204580582284c0007094460000050820084004802000514b224880c300801428866c654880011401e8128ca2c402104450241070200202c00030223a82061302481040ae9180e18c11048343c0d204480945155016078402100006430800208052080640005090b404018a1c61d6d182507002c2c194100c0930038ccc20c16802002011200a352082020090a0201830500200850026a44032901a00352041280003000005214c00058000000626a02c4480804c0001c4c0018022109a08024600003120082c842200c00191c000190080911a02b230000000d000194250000060000a410256002c04a60112b20050802005060c02028480202082562802440200200b41821998e00648180414c1a1a0070520c5b5c31c28c010168485000130082500820008613000042010f0340554514809102581e160904418c380c4ba81040920643020ae22060001a020020704120511042011a298a40bc014400089531b308a1400806180892269450002009001080208500000311487000190a20d00d1020007021140040a82082010a200c0548428228804084c2100084240fc4240059024c100b980c4c0100008402c0201680980224c5051100a0c2920b020861506e122701c80b8a41208648001e16ac80110340e80158d20043d170c04001b020c11882a0200023101b20004806008501a200c02564801004820088691908b00a0000165550a214b403808c320000a8c8400480001524408708a0a0386a0208dd212045a50a7b9032001023220504300b00042031e74406203516548808c412540001cc52e045257050026603005839093096c0a1800145030984203264001c30001015023020048008124202550004038009144051031800818576008cd1245214620804910d510b69c02a9500c0601050b548458081001c52c8c304026063160406c00c10400b210000040609200408800421a0882e0212006042012189c10250400840140217aa8184010890830087544184189280120a29101c054287940d0c80003d00c4051c284012520800002042291a08231500080244002400490201364854054b05003b0508c14a20460051100400001080938608a029181090010000c85826001025523701005620a91041c090625030a012204e08088820805010809cc3c24900028258000153a24492e080688620202004000020a2c80800111cd80d4924a1380b112841c0044020800f23a1a209c44919213010c1036c825010411918953429902000060040205720a88000a0087b00cc080708092995001511c000000000000000000000000000),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x2941c50f18b108ba409410a50202023b24c00748c4095625891424020403c048e01b90000128021008009002189db430cb420808d461814042250208510108a0040258409040100040001d620041215800071504382990a4e04480a41a0a00378056298420021007038dc5b44a1409c1030c12b18440444003be21198a8c02601010c400308b00c40608048100c60e03215028a601bd801860902884082008ca00000005ec589800805067405129260a684b218038060835801b250621104178aa404188a13b08802006a2a2e061412ec88180938f80ca388082300c80025e801d0084000440c0b40cc080809440c80014016a2eb1340d0a4a422242c046400490860270cc0000200e04000a385002848004a1424000821409000058a1c18208800501000088242ca1405a2bda00141a04e40219013200280a44600cac50040222800108010040018ab2808b034b1000020001280b25125440040290ba48cda180e600d27c600a44043b0410f00311100b080903040229008480420130944daa0227349044805a120624081330208103842110902404a80000b514a109800832a28253101b1013480c7248160722158b208b4211082c1503d7000141309fa300010a980141808208200010160241912c0502838042000200424881c003964000a8094064504018411804800404828806608224d13031719426944081a008904108980082000000ba2114d040000041240102f000905401430880852426a30010010404002047189520c4000013006108800249100143011c18c2682408d2d0a884a44000884509100540070210218122850208100910105208110680844c011a244082e59011354f1800082c601000086882a000401a8007420c6088001180013060625000014913400088000a608482c00c2005289100822c0028c2280805011114310001010293220080015115e023bb8214e084112209163a648612c6ca600a004241d0807108a6124170b6028c908150d02a2944905d42f800013848e1c00480a2850481a0cc3103316624260801160182010480340048280040100542230804086001c341808184c241459b30083010f434c106030419617840608066cd1412190c080c161c0030810086221500401000a09001600904020c03440083212334660461982c09050a2809001c3890e40000fa15d04914a2a0585408498a0368741243288470085c12100280329b1a430932e3448224410839420eee203d4454000802264a04040004614444050080a218a001a2080448a50021801a09083280008800164494000052303064000c400088318217000ac010002a08b080004031a08000c79564404d3a081122c40191080b044082504044804082050a240c2042070015004485108800112908a85a588120b218c1c406140044920008843006400001182548c710200101040040062b212508088614015048007a04012410000010594422e80000020800c8841048802c08114b214c74606459220833008a0901000900c410c01051301480a800134e001c089210020002100e0a0501a44c12034040002082080c1400ca8400062fc8641400075e0541a084421688268d42270340927180964046c046520a2a60800c842945680000a901204844210e040820664081230242d0091049672202ad9148640210090804a2010604808680444600784106e101128031f25803380c2d9892e84a01001152452680a400020000469606880a6a8c0010040084000a22010051a980311280a0026404c2013902c14002dea2d01429a120880004050008820c1c28d000048142080012142900090a0050e28001038020000198720308490013101a122212928581646ba2b40140009811480808198168181100010805c00bd2000980620808e2980f8e480c089ba414303a2a2b00200886e4288c1012a8f41044230526c00d608300e00c2690b28324a4501730500800c8d1bd000000029880208108a04830c00dec0328a054260383180409008301180688600118404032018a8cc423ee001110110c6a4186041c8142916d1d8e07004200210ca3500f600282c128091039284ca0e105470000d424100235c000100040104810d201002884045082052210140c315880821698616dc8c2004800804200a400004ec038901e01020121448d2354811897001926e202020528414812e88468c7851c14a000000000000000000000000000000),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x109211102080050c0034e157b10402100100438c2b01898aa680c008001300d1102c08418212c0014680085835590812220b20003805407004450083c04168c9902006133ca08a819010401086160041890a2450006018a1428c89a4d02000c5a00060ab00008001112ca87403222984040c084d84002002ad4008119a203c14412000041183ca086000908c1e932041e180048008140185255a448a40444810d84841081712240224c2140d28100201c843206c2430b3082880160001406604840082ae881058423042451820841011c480822836204ecd000282024220800a0308807012a5485001054300466c401222388850006010d1e0b2020006a8060c8c040c690500810610580632203201301a0104002080203801ab6087d24000220143893660170860863008008e00b009d609c8a208186022084009180821a214082001a18202600d1f01145030080102534838421089006883350184040008cf0112109448ca0221c294020c0186802152603005048a145004108d004e0061e0a094404000ac1415800122b0d0b4081242900802480cc4f442402108101005237022040858630014d8202410b92a2929d0104002600604420d160600220c509161c80052008020119051d808c82008c400058048c8029500090e4e39202cc298cc008b80c20092480c001c0010802984ae0427c240421100000a362025a400518381a22300dd0100088010a42014805a40d008b0005a16c30211028407019080002886011788024a82145824020107a00144a2238a10200aac82480c225840920501da908502800200128c0a80200e04200b128540610514342a01408108000b4203b82460411b31440051a04f000243513408415060c4a4006002c1041110225a4022241d101a50908008034e04013880ea840080894c8142840018000058d9008295c0c61220828181906080010a24310792c88540b00c010850809d8330050c80008854008018560b682200425255a803218c010241381040c0388802e0cc8c0114000254210c2580603640880c81110c148025288011083ad0180ab00d4028110081c08005131848222814895488e400411092023280288018822121440304000111190388d91330453828482b8c180649000240802410d3000028004d0120c2f3c63000042648600b028011048d3da00604021800c033b2810a60205553102a0042081824002d41044e04490c435128818a100a000417692010c9254da110105000824000390404205013004181b48158c0a8a0112428014a8924a00dc1080604330052300a1860040220c8d0100020803b482a12e0d31480805122354030043148448080a12c020450708649605078000040ed40003860080220868801228820a06d1300d10900480204c1c01044540032069f5204062091801822422142090481a00c7d0684116cb8800091014025600144842608c04f008006e4156b00810001520e1010040009b2408a39469002518080426500a202114149026004c890742028630410809fa02141024822200204c848b4020312841c2000101600100c438c1390aa12a026008102154422222930124c24040501a541249420b00019168708240020d0240c91423000410600110083716c402b01082b149812000b144688018602104cc8000e00805c8098068802670104c00545022500a440c431c020c906c02452084a01084080a282c5980c00054dc0c69aa0b8909220200284a010804820604c0098d50a00280c320d11010f100042108806901a13902631400021700806c2520900b8818101a20c8431c430000420820311e440340008100181428955a0d800053054203088292540c802744c4002002a09889149888400cd0078a4001148a940280a0082134071432000e004e186a1caa00010424884008a21600e1230823c206008880122c404380501803548294401000021aa144011a12015510d5500602049d94005250000b108da40228d83440107012240641080fd400804203640a42c00009006190493b144c00805203a4c28210501430181203902250c40508805404042088c5600d0784258a001642149a05a4c6108480002010000b50d148825141208c26020504081812102f283081c07080013008b002a790101c244d1002140a84465000059908284e0092118240010021a18f142600460429254000c0484c02192404313926040563020070270a10301a09101101644016a0120400140c08484a18403b03028a58092829bce894418c08244a4044400020408080a18318540044218402445425801c028910c04020081a0c8015a860041181f0d072a82a80a06c000001059020b0c2059cbc001280b443142180048820018244600004f000c400201a10010685107d3e9001050408e020471a13108a40f8020472640010846142004a0131911050328c42c3242201000c2a190ca908001007392212010b076009010630050100d118a2400132c140419014204044d882884e114c10c80010070430c11105146a1810bba02890c00010225a1a480a22a00200820108ca03900232522001081c209472b80630412029024198101a584080042a0000b104c42c384104c8202d150230086514009c8b88005a24804081484010d401600201002a68c20526251822b0029f1a20014cc8d704140120103120000038501184280c820190924042511320081002ae80d20208022d81840308206213cd00aa4001011001d006a3c98411400007e24485a204914500830000c48402147423420024022040e28c096c040288180000000000000000000000000000000),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0xad42038b0500104200426b210269a100699800041581012000206089110066078260a241c4002a0160896822294040651181010390b61200630640c06511c0010d244c268d9d11c26824083002000010214c8a81601e044000000120560010776801441a08e80c2851458047000e1c0490801181a099401100a6402200c008623600040e14e08061882c05010135287450040442e480810cb030cb400200006a908200021441685090c5032a8140023d40000455a160114004254948092250206091f8403012104a4a1a8a0844839804a001292424f880210a418200c21021220408825202096204426410804c220641303245c110992884ea340080085400002115ca342c82283045e44024501090831041405000113220020820040105a412413acc000060c4806a00001184a440030901710f0008068c908010c11088e5001903880970310a3400f2801eb8020b102c86200a4a4000848082021244103007116048120a562200148124804008010ea40584004c041944480120018523e022203617044000001130243cc020c5208c8041a2000c722c0009c606c00440c8a2001819c90883001008105022cc133450278c00200810048815a332289004083d4700a08102819145c088300390040282030500162040c20de00230000ca5a1e2384c2028000300424020901051a080f25410244402408500c0a100000033408240932122004d0811881090612a023cd045480514c30004183021141046034481007c020244f244001ea948001a444054008105728128d00400b10a09cb22a82115a8201814015d2c8401406080b44402000240a99234200a00007cc01500632932822286000029c4614290802850d110187008101020462388446b189032120a8309398052010882000980080894c1b00081410a46429a461081000372c2024224d2102001a008c00381060e0408072402aa03ae14089182210c20200471805161680090140c90008090112148a07c7c20270104a42a1300544d400846c460081c4452a10a0440645650a702d4100212009c2e0000c502000ac00b006114b8404003014086107900e2a6a61800b0d00800064d044812d83a6c010011200480200b4741021820a84e6016401880840100589804038220c19000850541a48140044c00c01c084000986d4a06582802102d0142d0300868012081a02c8a03520580a9090b16b48a09889002090c02020081e0200908002200885004c060c806614b0643e0d818019711028940020c2061024018800709406325044682ba400000004880101813053a45280a04a2830808510452081405289100850a00422445130182c826e66041e803c03011a4632c00003400f40883006886e1d11881202c800013100032909864048c81a1b608204a0882604080323a60b04000408235d88aa100041213482ad215a2300303000b20201003532907008596112112202419103801b4174040006c43c0a00406a0008a034c1a80382e040060104b0061c1240090e024009163c200000860850100602910c4009480101531803410104021089112c1542204804709100300008a461792024c09000a4c0002010381006094180542485700453844140000880b3401000500c004000005a24441c2ec08291801400ae28448029002010d4a20012618762414094c18022404121042040e8c0081d013b7422420b00089042440c149300102a26488114185080a008404c4221c0df2600190934141201494404801100401cc08404a6400009004409409a0340e20008040640414281090802096f0a050a9820130a324d0040b200864488a528082a084140402c9183e02c000141d48b04242806029086144b08000244014118b280068606000554041100702002a610a28049a98284ace00611114490140080a8000e6560320a00600029200041241a20413084160320128882018022401684285001a500009480b22189049204082400e20242c018602842560a2010608c201000410c901c40040020dc65d80000c4b5482881146d0002013024621804530a0012c84080118d4242c012b20940180a80421a41405c2341001002c0450230430a10028882c0a1010c410052b80202a200064d0280411c080802844402a4a2209122012c32392c7900b0000100002c28ca860020860434180804c0448988d044400280428172800212001101062001230571030294084608200e61c48d03803108221012c00022001108688022c0882b360645c10040441072ea10294c24b315009100880080344222094302006a3021878403830024a510c0e004800449b0c60e06301a58040200696c81408224805809046010848200c0574044231088448154d38400c000240104030180608648c65004418c61001a0e9008345400114082c7248011842010b0a801040041304bbb060900a00190122085920c5088018b08200c38001013861ba8a041aa66342011014010623b80c5100123100ce840c81814302092860222440804011a0114414094081649c8b00040004185440006118216009a9a6a18010cac00200144b120016400427027a008c227c310074004047c00b08860108900c3029a803842c2a1050440a29090a009105068045080d0012080806246b3340100884000290c6200510118130864016a00ed404006f021014400945440b500189010404d10008a0a22000008a2a3a102055000a73000c640400a8c8420820088910038108d611290000c224584035010115051c04506814901252005e0830002482a8802949264200001162d020004102f164230f400380030a0588940a209090c21701802041080484018071220a44420002309d081840ce20d0c4091e0080d234113800108000c912402800aa410a0b000531203080800a050d04406a008200000c21d40f90384000a30c0040102108a08b1801640d688a4813144458a005220201000566285408004472014000000000000000000000000000000000),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0xd9040c06c0020d00a120d324c98221801214d2402c8296082d34a0020300b4400093440010210102a440431086831ca02042c108661441060003941023984d00100134c3c0801406400803801451a8316100401d14868480200a600380e8224003110c0628048408244e4d0213043481081009ccd04452001207a5a04c2c80400580000083d86c02e8980890430119183a1843300218502042a60890a22046808f048000180001f880886400420a28405205513203821438454f022087120c1000038080912d000a0370001d3004042884290c4d00064404028c029081244400902104841524bc68298049480c8344110280103782c43840d1411a09a00302403808e100055104512006bca11e3800062a20aa825a88850449601040108228213a4850b058029290400601e008c052405803730a01184ca82241105c12644221a898260a0000101040b101010004afb0201035600e180062409004076092820a70801000990501220006a102118912a4080cc92a84464241601002c72486009280828e842180900010508768c100142240028a80015000b88290409b502c61302c96200840228012225510200c0804091012242910423484344082080d14400480770400807406a15042102101280e200230e00108608c30042864438c1954958882420030494040200406854001a980c8c0891080a24021e75001168403580402b12000440014c00a986022e388a4220804400a32bd224080aa06e44040040e42630200e1669008480304804a4418068001502080911910018471121230064086a61865088000080a6081280c300810c22949800d088511402478000992491048a400028f8280770140021108013c94a02c21a90b1053009e020a4858061611b22121a4024a402654004170100f10c0350240016033468184670080222ae2804204009142c88a40006a00a004080820014060431280181309132686940000270b8420104080040025e58018c110831494496580084428883110300004081108812000282d3182622108485a184249118e092470011d2801d018040444002d8600080002602a211c0741a41025800010419008905020115002806cb3501000809581049040322545101488c0000066a121062080091006a42d0c08709611c428462880208430083059444203340500c342031c98c581020060604c09012040800051051a4109184b10001c021288240812c84800610304211068ca0020480900b028040128d6e89704000088440e22008c90080745c00600801082254044109c238027820b1808200e08402840001781000803214a1d0802a06810a5889835901042200102268100004487646424a60046501018010e210888014004b264a004280021040a93948029403295ca0a10029d101894001090ca6018001389a40009005727d0840414d8928710058220d300418668060a4102022a06a4202208461600201118580006e930415e1880084a301826280201b20208190149115449012e08120a13910205141a9ac10432506aa022005501048221309037084d05b0400a3004100089c0061020044880342148a0441028608d264200e0080010404a5840600a225a04a54a48c1206101540430241892952902d222803010d29010400080380213258830a04110289421600891002043001c880041006280106d059087604864220904055002202ab05261041acac14502044e42824083a4049154449404c082026c0200a320c062908008c3d41064bb0000d0c440200343108220212b02a20204128300b30c100658220d00470a48d94101085f27500480012c8e4000c0329848400148c045ca0042829d4a6014a0094e4a81042000a1002932690014008884238400c04053100329213137091000040b2204002210404d60c88d2840b02a0085c294260080040f400010a01083802080c6820f200e21c84110152208400803001d1700804988022381108800010748bb58a40100a068048090200298b0442106043000909a4081208a4201c0004690c48412c5045000081024048190303002040d18c9c6021618050166021114d0608061082008a310a11c4348708185a12b004480082304242b300000188940451522601049040d480800405669b00a005440205048804c1040000d20412c1701c422a032000080030da001110100c05c00a5c4007124838c449210c2d0908422320c65a0a0002408844081000060446088a110800d34914946084418c00d3d200100081040210e872000014b0b26448640c00a4610301400208081002802b00012889a14480102100a3aa2200807310c0b166034001205601847804074100153201292012c24226c434300d0928203c806504684ac21a02949e4008442001407700a0f8a0001289044924c8000f12014450885800c94a21840806180a40832808000088530c32b081300624244710c0044c448082054000b00c1129009060090804b343802063213810010113b02a8081225ea628011008221288e3a2030ca801940011000246a0100d6010b4400573c20122808448818980cac00150b010020101490600212088d4954c18e1130a10061883084003862002380a404204210542b01700801077009001145808208116109621044a12240448100818020455222400a2010802349a06431a056c8104a08e80054000a8a001221400418b708504000480c210b8a080a480309271a0040341213110aa49980812a448c42042b0002240504c800400872820a4837010048123000c380356040206fa9000404046810404000028320c8ac22113241d0441220a990c402867600d0125018803c0300104a4a00d0685092e420a208401040349105088ad20aa822a30000e3c429eb002451045500043880e01206002c82c4145810e11a0f60400a044116098094900ca0b1e9254109042048011124084a018a01011300059184a108a1010065c00076028005a448080e00004182470822079510e1420e026455025010a2821001308808fc0000c0000907880b10222848832a102050c2006610c2e0c4c406104880c8ba01b0de0800000d001009a1902d2f0240025110599c8040840961064205939120810900a3018446001220b80e00328020090b0945c010043460ac51400e0080130140081e196400400590ce20414e000304114330841a102029c60b084610112a040420400116480011680602002965a0834a09a0125942400c220c99265824280582001b018104d80000000000000000000000000000000000),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0xb1983901440f530881e0a4448820800000c20083490280c2510294a80a20040a81804402001006c046900528c090c052720448008107d4401308d9c084811d8014084008522c488a1822810a281090004733988205828441d424d60c0015c4089048580200141662c0837008980c14254201401e252c30402a10482d0400424ac3000801f2d001c01020088804d20039d2907001012e821008142a82d00c0822418140400c1a80044321024d80a3c2902190008010809884468195b0132a095ac02264038000c82c00a05600000084950822c468908cc2401244100b00044554a984048a02208005892108060028221194c415140220210053e04004802a802231504084a5804a80102c001dd59c52988030200e040201001080102a20e501a220c0a4ba3040801900c1009082148d20224880106140044890d8061d24140e400064004c0180015042206b1c0210018201080d212e4c114602c540204300882190430092b408e2444414280001085081c0c0014b440049105049080832086c00605c50809a10104200800701201121424018c004111034304081a4bec13290130280a492004946c0443a804e90222581109040519000300001c8e4a040302432c0104b010c450ac40831504083200ac00000881844da0220010ea40110b190044c4283c2850428a24520e048010980180c184405aa4e281780c3710101c12d60112442020664040288c008c02089c028929a0080017e88b10e481000e2300900800d6d5c90424c9400000200c052b00004818800004a1483801888e11080514ca4ac804219160d100020a0008c0dec40a14100ed1c40002d046a320806c13801098c03888084287845d252038ac0000602209241a06823a94220c8680611a3044080859022080400808906526e00403870d180f8801d1c5c048814028008488ac20001812102108c6040419280200320a6010401025e80482189c002102085aa848660882176182059400006c040522103824654350650026988c000881028100921a20b04a78d0201201025731260090500340224c3420a1104520c240918c590508400684e02e8c1104022c1840004b01819a0006045a214e02a1925944492025220a20865a5088d000bc6300808a214101989011040400201042d86592030280804f0028818040310212512948f89040a9251100202000c08edc010804ea20c028222000291482203102124088058432943d3184905280429802da1302830c25703002380182520410c200108046281aa0c860028801c082940f000440300202261af0086cb0a90a0c0a18a484110221a00367802220a021905ba400020102740a1a9022800e1480120e020451804a04a2b20480080950e0f00c20498f1411800244406e20a10104084006882103000caa20c412500120030005a1c84092840027010a0a028c9c86140008201006012428024482011a00404100817989581970080008274000082361000d880150f0801c0114010fa8104a422842a00b8000600404a8b0d30145d0a8404005043274188c0a8808090ce00c04091064740680cf0204f0010cb0482c02498c3038c8407027013160041022a148818055a04401004028c84ad4008360d26a302866242184a2840082054088b00c0c004000000a830178b1454800928198a4600329c105080814444498400a0640020494168345ba38502c09000041cc41844141121328012114830600c004190c028102882840b00348020200e858084b00000a801c66118821404028414c0010b020189120120645183003114591400000400032482834842542082a240059091002028ac11c4201112100740108504c30e84602895848eaa6000140480001d6a42800b028440a026007300083708811b8080d9144300170a0b0009015942160825743501eb10041952466004a164281004000e20058c0b82088cb200560241b012c044a44009c1880050201c5dc0024000000bc4c901460123008812ec548902028242400065b540ec04902021d0024ec00140050804810c060210a11181c004001014468990101c290090a9090221416507012825c21071c00009907c86152000028829420800290503100888b000070040141284810a2c869110860041403090203450b30c180800618e9244008cc410f101c000804040284580088d80b003600168314021892920128aa8960da000904391051820420008009968002092111024f40320092065040824013a151000d00008165283154106001010300c106006808800c5920090196c11800080348215220421308601040120926082028471400d90e0466cc0441241040001c81221070242060c0a81c01228851c000814420051404ac00080fb01804c040006230288400f02202102c20a9d214c73c14a40a0a3018c18e54070058200a04008f0080802107620110010e11502d20005160a0902208508c010181045a841440440b20220c19606110042240b042001009482090d02604202301400110030cc8028024aac01900110d402406c48a98208840380080908a010e80088288158952030048351862244920d1117150a80001c4029000084e4982207b100104c01500a900290d0c067018130003818820090025563302809084000c8c800118209601000cb80204031008209100a2a014d232043068730a0200c0840c800440e1000831cd90f2a208003060104a06480042818c241a08892623616060104047890146042064a984bc10174408800000202810e82000154622496008000054000105a6240089445120124e30b0203443002b6500b068805112024800c8928200428a221a500ca03064095e568082089828018004481a73a844188a00d9c8000b2821900250838424204001488a107112600e8851004a1185990829a400200168801d88906611585402008419e98200424745032004848173400e20000163508222d8880014814641042b0000032893ee0041080580288820261002918022a00a50e4c45c86019984013003c028d260c0aa1514224001cc01a22033500201004909210828c010158081a1f3102200014085114b2409315209094a44400400c0111040100499482cc08c184018804e244090084e0e82d2a4604041034d4002014a2509101050a0c900806301048500c221585140601c102201011b7f02100870110a6084250128d072b50002044600002011000830650182a1c72000380208042809b1482801c40010a44006844a01208c48021420101b0409c800640010c19c0048882608a80084414100492100b30018902f023a3ca840401411154801811808307420d850be4411c02c7180918490884020003058804c0000000000000000000000000000000000000),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x14e00800c70109041808996c901290051424c82020c014088141e290222220470503102408409129911062c2882029189100a80002020c0106050055c0121b01924300902002887601254d5a0444de6a010040022820b05442ac04090884c00580a5ac9110b22a0c098603088802204401d54d40206248a60941100099121883a0100b0049002300c3800144a88a10081d348002104411120ca480448470a88a80610c009c292884910281201060032210c808608a0888002598524609c000084202280080a3814603016c70401800590c81241848502c40042b050104080a040049804371688410c8060009040054082012e01080a8806921008000c014e0854262d14420028a080018400f07034c88414e0110201150000134c00a2207ac1880000304ac06864e01a301e8320092606510c801680008b7004021a90a700d0130ac40008042ea1001220061c005c0018029000501851e65d0200a8025a7014040e12d2d246241008007011400a412541464502c4000b3002003412181a0180008829b1800363100a1185a010232081d82c648144420024304b10880008085919e6011460c5092440040a300012c08e5182080018015a4403908804a411e0c55854818c0702408820c083260001c0c09c05a02011868ac5528381a1c002000b810972144012100681ba680961002180023011100b300080002b8047c04842e24284d049d02100810c1a152024158002508390ad14405009181384064206c8cc86182501a8201a016810a344002440a484100112e6a02981a4a5084128d800708500347012a83002d8940041000002001c28044930a0c086112b0188c043009022680a50c10163441080438842020c6062064124a899000805800908040071ac87c458104480d9411404940480805002107a304802c20538020fc8061580e08195312a01c046e8849350181060c408400204982c58c0437801b000441a5010a000a000004240640c685d00163a480166002303e292000006104a8040100005148a00b0629432080030e8d1107100000854118e2802a021000094cb0089024862024456601504400c4960401178052a62ac04808001e30a010000c20818004636320016a040085430a2173044e2218180211000001014d48e10130288912007a2820828180a4448a074858112062506c40029000000092f194aa02a0a00500019420a4122070cdd05b62460401944812800002880414e00d0101f4a040101a0a022039000118226c034014d03a004110bab4290090020540006871601a80410805062641430181840c22020640804914700401318407010002938a0804086004c1201080041a806c2665a080e31040123629d56001002006130d2050403484a42212c0d880a07241004210160cd84410ac1244200cf020042bb0010c440030880400893802a40820729201134248430040301010108481048040052248820e8c800ce100814c8002341b043224290c616002808048020a04204004604340000090a4495688804084c10471840112814041204058888250128b9300000884d070002e828da114142a01106816884509044040043040095a841518007004a81028221302126a808401449000750598c0109a051d01010d2220280002248acd3e28c410018b2138406200404420486b8002602ac0110811810002a0cc2248f0020c41004cb08840052d288041840004240122309f0c6080116d10c4944820049214800098154740c80080e400c22128a10b501530608004b40522439c8010252050710b20103125822006218419401418240261c0282220900069020a2213a0d59900400870800a200c2100a011876580023200440400081207224580004848c070d48ea2c008802898c141e0a0000881722040000a308482c014240244f9800a06a012840010a402b02800cf9120121401a0908628000102274088000283c1418c8a008801a2b895870189090000d12270240800101100262000d370c402804218022800870801004cd582e42228204b000482220a01c320120c14014c10c2300220d2460402684705025204009ce122501690008306540568428a422180138080098171540c800094249002091491845b440083187c86224012100010c1008a5a5001088699004118200789221982a00040c4084401aa032000eb090211010023010e4268c004118a3e59a89220000a02225840405c502c84018cd057000491401080ab242064220a040a9007000c5410ad48010610010110485108b40b04402a141442d8a0ba0007059088000064e8a40520888d0102410140a44010c7104190810088b54912848000016103100102102820090080a00343184a1226106c16200099408043980098b8208922500100904090840404060100610921644024a7020812a00e48801008860011184006ea100207980211241a84110d9834042100412702808d81a4221290960105025864300200400355ca36240104638082d3321b00ac1000840241900308100828e4a000407010c6401007144900813020221810c0c06141323050084100ac03470b0001502004804a16ae8441002e059401601b220c40004e0220282c04010297c0405803941008a00000a40914c01031236d05d9870224128214c000500282a02a94c7a480000004a0011b052302440d097028911280c0a0820a2f0024488a06404389594040000044200c0c223910674228615080102b400263631000c08218000402863c00080901aa32a500f4401034918011054033511202309204880699480004202a00a38c4150800004704458b8600082614a3068028945000040100a90430000024a3e062003340092e34005d0b18130121000002800284052c110006c00f61018d1a0c902001081183040c0564908bb101c02a4654c08380d43009f8200e5021a009062f042005008090149014414d8091040d11f09ac70010084800d008004c8a924130230318202108e100841163404185280b220480610188c06a443081828649100a1c002000004100148da0060aa40716005087000d8a41085292c0ca02b3a4400410928112001162840b402c020ac0520c309989b0213010e40c480501145a84e0852000d41202542c1840804205c90590a123a10901f100ea00008006680444062000c20043480b2ec0b004240114274840e8002001c2c0e0a551a8b0c40202d01c8181c000326081820881207018c0950d5183c412900884e0112d400c000820c53881a4000628100112485183144033cc4d080800088469061200211140931a0dc082620402d0c42804636000c6ca088000c02c0c2416002006680011a0513141524128014407000804123125a5a4381014072d200a80205d33c50c050004a00c001d001c3002240042ba10080011a86405807284ac201007688000b40098453032480260bc062c03930b01a906000008c1af0222801964000054402044039410899607078010c000828a0021145a32150839401800080424b008a808403a402081500104800300984108b476100c9001028081040506a10011a05090c1240984d000c01071b40603140e280800a2021080001c831250cd20008882883080984226003040240a044908a4a1c80184300a88a871091009298244411042000965c0804288a914000e18062004900680402e08c244c8004414832892302015955c011022008886030c8182a2684449ad280d001908848101aa11506820a200100402b3d91102d5952403708a00204806124c06c2401d500503040182020000a80448c4a0208a1a30444ca448108120460507102222204a3c14088140182020992145004a4049b4c880c10484071800803940000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-18561) 33800 1490 35760 256 classes (44,23) 742 741 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38561Form100

namespace FusedCofactor38561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1275867698) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38561^2) : False := by
  apply PowerfulCofactorCharts.exclude 38561 1275867698 197 [(-18561,33800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38561Form100.verified
end FusedCofactor38561

namespace FusedCofactor38569Form60
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1275691265 (-31369) 22440 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1275691265 1490 35760 (-31369) 22440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31369) 22440 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,6,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31369) 22440 1490 35760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38569Form60

namespace FusedCofactor38569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1275691265) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38569^2) : False := by
  apply PowerfulCofactorCharts.exclude 38569 1275691265 197 [(-31369,22440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38569Form60.verified
end FusedCofactor38569

namespace FusedCofactor38593Form57
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1275162330 (-32095) 21432 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1275162330 1488 35712 (-32095) 21432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-32095) 21432 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,7,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,6,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-32095) 21432 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38593Form57

namespace FusedCofactor38593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1275162330) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38593^2) : False := by
  apply PowerfulCofactorCharts.exclude 38593 1275162330 197 [(-32095,21432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38593Form57.verified
end FusedCofactor38593

namespace FusedCofactor38609Form95
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1274810011 (-20559) 32680 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 1274810011 1488 35712 (-20559) 32680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-20559) 32680 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x64401050019101122ab04061008c68cc8460c4000040201120900014e0801052061400b04010280882bc21b880082c2c0004d0281ec1022581230224240360230040111248708016a0984170801a0a0ac700851089300108847d008140ac804ec5110015903910c0000a7400871000a10a22000812854d801100000a411010310048e784980094c05804600482862c001020881200141b060000a0580e0020481600208301ea0b80831a0040724e66090221030880051411068088010803320240c86401804400200a28a000090a9150642a0080001014378831080c06802021a90130b67142048671110917820400839dd012405a08315824035c848121100428208001007008c5880a028c81598018a50491224470ca20a1d00c9a61010192d20a10009a852651420010681840082424c1c21d01884029083455a20d84425a022050733c4036c204000000a840518140400204aca00c42a988108420c4030802185200699001022011b4020126885119840ac32100004006100019517056b402501004141601381248103018958a1281c444604b172794601430001330012020b01050250203e8a048901800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-20559) 32680 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38609Form95

namespace FusedCofactor38609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1274810011) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38609^2) : False := by
  apply PowerfulCofactorCharts.exclude 38609 1274810011 197 [(-20559,32680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38609Form95.verified
end FusedCofactor38609

namespace FusedCofactor38641Form15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1274106104 (-38191) 5880 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1274106104 1488 35712 (-38191) 5880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38191) 5880 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,6,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38191) 5880 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38641Form15

namespace FusedCofactor38641Form79
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1274106104 (-26159) 28440 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 1274106104 1488 35712 (-26159) 28440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26159) 28440 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,6,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26159) 28440 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38641Form79

namespace FusedCofactor38641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1274106104) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38641^2) : False := by
  apply PowerfulCofactorCharts.exclude 38641 1274106104 197 [(-38191,5880),(-26159,28440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor38641Form15.verified
  · exact FusedCofactor38641Form79.verified
end FusedCofactor38641

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table38401 : choices 4800 32 [38417,38449,38497,38537,38561,38569,38593,38609,38641] #[11,3,0,5,3,13,0,3,5,79,3,11,0,3,19,7,3,0,5,3,0,0,3,5,0,3,0,23,3,7,0,3] := by unfold choices; decide +kernel
theorem exclude38401to38657 {b k x y : ℕ} (lo : 38401≤k) (hi : k<38657) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table38401 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor38417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1279053969^3*38417^2).trans z)) limit
  · apply FusedCofactor38449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1278344190^3*38449^2).trans z)) limit
  · apply FusedCofactor38497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1277281367^3*38497^2).trans z)) limit
  · apply FusedCofactor38537.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38537^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1276397366^3*38537^2).trans z)) limit
  · apply FusedCofactor38561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1275867699^3*38561^2).trans z)) limit
  · apply FusedCofactor38569.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38569^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1275691266^3*38569^2).trans z)) limit
  · apply FusedCofactor38593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1275162331^3*38593^2).trans z)) limit
  · apply FusedCofactor38609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1274810012^3*38609^2).trans z)) limit
  · apply FusedCofactor38641.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38641^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1274106105^3*38641^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor38713Form43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1272525858 (-35015) 16512 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1272525858 1488 35712 (-35015) 16512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-35015) 16512 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-35015) 16512 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38713Form43

namespace FusedCofactor38713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1272525858) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38713^2) : False := by
  apply PowerfulCofactorCharts.exclude 38713 1272525858 197 [(-35015,16512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38713Form43.verified
end FusedCofactor38713

namespace FusedCofactor38729Form125
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1272175357 (-7479) 38000 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 1272175357 1488 35712 (-7479) 38000 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7479) 38000 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,6,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-7479) 38000 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38729Form125

namespace FusedCofactor38729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1272175357) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38729^2) : False := by
  apply PowerfulCofactorCharts.exclude 38729 1272175357 197 [(-7479,38000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38729Form125.verified
end FusedCofactor38729

namespace FusedCofactor38737Form116
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1272000197 (-11825) 36888 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 1272000197 1488 35712 (-11825) 36888 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11825) 36888 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,6,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11825) 36888 1488 35712 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38737Form116

namespace FusedCofactor38737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1272000197) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38737^2) : False := by
  apply PowerfulCofactorCharts.exclude 38737 1272000197 197 [(-11825,36888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38737Form116.verified
end FusedCofactor38737

namespace FusedCofactor38777Form19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1271125301 (-38055) 7448 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1271125301 1486 35664 (-38055) 7448 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38055) 7448 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,7,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38055) 7448 1486 35664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38777Form19

namespace FusedCofactor38777Form109
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1271125301 (-15015) 35752 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 1271125301 1486 35664 (-15015) 35752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-15015) 35752 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-15015) 35752 1486 35664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38777Form109

namespace FusedCofactor38777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1271125301) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38777^2) : False := by
  apply PowerfulCofactorCharts.exclude 38777 1271125301 197 [(-38055,7448),(-15015,35752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor38777Form19.verified
  · exact FusedCofactor38777Form109.verified
end FusedCofactor38777

namespace FusedCofactor38833Form103
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1269902971 (-17615) 34608 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1269902971 1486 35664 (-17615) 34608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-17615) 34608 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,7,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-17615) 34608 1486 35664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38833Form103

namespace FusedCofactor38833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1269902971) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38833^2) : False := by
  apply PowerfulCofactorCharts.exclude 38833 1269902971 198 [(-17615,34608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38833Form103.verified
end FusedCofactor38833

namespace FusedCofactor38873Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1269031675 (-38745) 3152 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 1269031675 1486 35664 (-38745) 3152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38745) 3152 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38745) 3152 1486 35664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38873Form8

namespace FusedCofactor38873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1269031675) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38873^2) : False := by
  apply PowerfulCofactorCharts.exclude 38873 1269031675 198 [(-38745,3152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38873Form8.verified
end FusedCofactor38873

namespace FusedCofactor38897Form71
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1268509614 (-28815) 26128 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 1268509614 1486 35664 (-28815) 26128 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-28815) 26128 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,6,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-28815) 26128 1486 35664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38897Form71

namespace FusedCofactor38897Form89
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1268509614 (-23055) 31328 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 1268509614 1486 35664 (-23055) 31328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23055) 31328 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23055) 31328 1486 35664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38897Form89

namespace FusedCofactor38897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1268509614) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38897^2) : False := by
  apply PowerfulCofactorCharts.exclude 38897 1268509614 198 [(-28815,26128),(-23055,31328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor38897Form71.verified
  · exact FusedCofactor38897Form89.verified
end FusedCofactor38897

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table38657 : choices 4832 32 [38713,38729,38737,38777,38833,38873,38897] #[29,5,3,47,7,3,5,0,3,0,0,3,11,83,3,0,5,3,7,197,3,5,0,3,53,7,3,0,59,3,0,5] := by unfold choices; decide +kernel
theorem exclude38657to38913 {b k x y : ℕ} (lo : 38657≤k) (hi : k<38913) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table38657 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor38713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1272525859^3*38713^2).trans z)) limit
  · apply FusedCofactor38729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1272175358^3*38729^2).trans z)) limit
  · apply FusedCofactor38737.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38737^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1272000198^3*38737^2).trans z)) limit
  · apply FusedCofactor38777.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38777^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1271125302^3*38777^2).trans z)) limit
  · apply FusedCofactor38833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1269902972^3*38833^2).trans z)) limit
  · apply FusedCofactor38873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1269031676^3*38873^2).trans z)) limit
  · apply FusedCofactor38897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1268509615^3*38897^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor38921Form139
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1267988090 (-279) 38920 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 1267988090 1484 35616 (-279) 38920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-279) 38920 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-279) 38920 1484 35616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38921Form139

namespace FusedCofactor38921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1267988090) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38921^2) : False := by
  apply PowerfulCofactorCharts.exclude 38921 1267988090 198 [(-279,38920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38921Form139.verified
end FusedCofactor38921

namespace FusedCofactor38953Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1267293557 (-38665) 4728 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1267293557 1484 35616 (-38665) 4728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38665) 4728 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x540e4408088010c9a6a9b900828040a00e1040100640208c8109010e0000010005611136043c0b07b8884822889221000144024c91e0b0811894964400a080320100124ae184f0114c4c6983570223010100408892300a408c0a88a041b35c3b0c921660486200400400422c3700008c22f0000018508c40120501c00048c003dbc49023010104a180418482484244220260000c610a1020100a0720820814d00003d4800209606b8a4407c4a815112c8410002b014260102c04101000052b354e04014040000a109200900018610002a38028818024001d084703bca51084b0496014f4298cb10212c1a8446a62c6ca0160428b0028607258e84060c8010280920501100182854005131402d0c5814380aaa56440a310707827464106b82082c08fc6502b800006400083810519d28983626620101c620d5a1241490de211008d1a1c08900424324040443800001918044885801c60095c0b8a004124a006c00180a282120200a222847605104b70221000e9424006080290a2538222c49430a54002044021100c4f20b4692244504cc50c50434a915e318020590c8301054809110800641ded400150925d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38665) 4728 1484 35616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38953Form12

namespace FusedCofactor38953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1267293557) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38953^2) : False := by
  apply PowerfulCofactorCharts.exclude 38953 1267293557 198 [(-38665,4728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38953Form12.verified
end FusedCofactor38953

namespace FusedCofactor38977Form121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1266773282 (-9695) 37752 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 1266773282 1484 35616 (-9695) 37752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9695) 37752 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9695) 37752 1484 35616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38977Form121

namespace FusedCofactor38977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1266773282) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38977^2) : False := by
  apply PowerfulCofactorCharts.exclude 38977 1266773282 198 [(-9695,37752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38977Form121.verified
end FusedCofactor38977

namespace FusedCofactor38993Form97
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1266426728 (-20175) 33368 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1266426728 1484 35616 (-20175) 33368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-20175) 33368 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-20175) 33368 1484 35616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor38993Form97

namespace FusedCofactor38993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1266426728) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38993^2) : False := by
  apply PowerfulCofactorCharts.exclude 38993 1266426728 198 [(-20175,33368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor38993Form97.verified
end FusedCofactor38993

namespace FusedCofactor39041Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1265388487 (-37791) 9800 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1265388487 1484 35616 (-37791) 9800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-37791) 9800 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,6,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1212a94a8808003c7124211982010118a810510830a6958094080900b6b31060380700392a46049801d0894042d80104c43140c34c015780010c12003620a8aa12181410506254201152002013d44125014041382412383c434800948804324c1228000668500e8590348046e88201292f126020a2102eb410150788400400c8410960a1136040568301851493644388a0213006086713200b0007c00a831612f0242a920300c940a208c64bd00004030411100030091ee5448d2a419204200b85061095cc10c412105901364800eb0000c11c08b8f164005420c714060508a80002640cb02b08190a88e000006930c280204118a200052051cc4801242ad41a8182148406249181d20733541220860020012e610004c200d18627021100902242400b8602812902444a048714888d140802c2b6180000d711380201410202480088da0e09c128102202d16470824395008521882000724908072a88e22700864d002088d60a850012b60c90141503122002c8a3984002591701a01a0862800419a09802c4485260082800740e264210060104901f0a014414223070488ec110444c100c1c02508891015096000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x188a000045c5080022022048048808104901304200a8a2080a021440305001601012049ca00010110808888400908012004300202600300128004800620003012860a818c00c0800000306088404002100018c58008034202184290282c80020015221148700050210842804903878000080403a58001242080800221002250081800c01100401401c9420a810500420230020a014054090110002200800331320e0106180001400000846184410048102810409000120822044008b4242001248200004860a008822810404898014a009500020023d008000000003564002400036000080003600012001356000000000805e2002000548029401c8901040a20880203090000209240061216880110220804000481040a0409004110c31080000940000c304038260660008022000442481501402820062021005040a82149401401004401800c08052200422000a082124000d2e010080000f0e04900a10842050007094422540020009a0a04a10c2021600800c18c000420010108830600000081801cc0a830a406000210009000a40060032020061002400848010888808440404029c902404034005060114202808228a80210640490400089009022022004851d10000288c008ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0x20b104310216011053091120e9ca200401844955160c0a0480800100e0012d9440a1436083140390c121689044098c0000448fe106000804724120d005d408614018c8481055182120c020608c010234404201ab0b61050d42102060409180e4928010c1c051142008c1c84e895000048120051e608420a020500a320c9120200428c844065344a03326200002084c88546640828508400510b9010421181104023810006dd21585f090c002001608050221a020a804c40880c00247824040899450914580210038020000940b24015518484060008a56011908a3200d62e28a10002043993111042016402105e42109120025268009390502041e1250d033108c049400808df2908624020850c1494000441019405090a61b88021e04621a00024200c38120d08184824098007082c0086c08c010267c240c401008e052000e1aa0220001193506008500013a060a808ac21183a11280908080d14518414e26b05680250104883005960001c1b21508940b100900714c0362c04011102c96d80148e001080214060278340042698810a23805091112810824184c85cb1003005211848291b51002211e00c080641a32065402482002582b02555480408d02045438008886021010010406d1b4107232802a0004070960068071e8110204190a0548600ab82080560221a28820052c0210000b604201f10193110c9012850b08028052408b0420d4024101090c83e180005401628024290f016030010b640840402d72048200c854500000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0x144001348ec528958202b38188220218db0010c078e01c05345a00602044705e029e2cec018c8101926410e0000a90058829d48f6484413430800a820218008be000620ba123c24910527410250da2054f0820b4850c02b00820902186840444450200220ecc9202a9b41a6f0002100243040704010322107100700a35a250800401b92a44a020062e7548202a811a0240a6040050894049043098039a6171400c422c4ce20b103283118d528400622c50e22848421400030094a600c0049080c0948f082001099400a290128248200062620f6d800ac744844ac424c208144165d028008040a81c464ab1483802045801a8081000f8404211581480d68b02681040d1144a6b18262085000400202466238191acc88240200162674042109180343110306010944000c902064986840890070f02004100012e1a21a058ac1c021b0810c123218db382a02503284845292201120e448a59000014805010b4253390cc0921260000010488aacdc04044012c010248d3420039c1c30085420c43400285020883060858b4c160a0aa051358840042202218041c900a0360c004580110e420e12402e8a28a1884f098401aa16100808226c58171838421000111562c0800a84504221101021141951260a04c4008810cc0244c82152b01412444d404c2c800050a834019140002be448004802441a242076016640e08b2133c0031a6000d20c520080900620b05a3280f1030b121064000058838005788002d3080a0a1202a004a0826800e408a200c06103445050ca420e1a892108814c02c004204c0298068180c103c00960c2d084080a00089428218043101a0820a49882302988c200004a946a900240410800800000000000000000),
      (73,35,5,3,0x1eb22c742790b8d135f,0x7c144746b1101a703985d48044a60fc407b1a0cdaf053704206684da047eec18000ea691b142294a421008b2210b801c16511f4a24496b17088000d0a10244685100042f771f3480f2280823723f3a083c9940c4012132c6130481221044ca1d4320141011fa882256084d24ca6c9924050420a1198809c06740901208080a31c118e403802a2050428ec0ea828824013fc72211860a000511c298ab92a2102103ed61a1bc00a2b80466586aa6c6281e048280492041c0d001069582300730898902c204049c118054b05b04104719e80f4e40755938920929264ee0d69259331d20030d1610724184a0a46004209aa10036f9281ec1d0d600250564003242898004294c00b860d04054026252150c800951304f0a90000a13402930171c001593baa91aa84180075820c40522410108c0d0ad0231a02282766684688283d4d19152eb398b00e201ac0238068ce6ba544c595e0a08b10b33720a282c6205a8581884041225011820d7000c10a8c4aaee4d4001c74065a0164280004a879064548009854252320150105830e80194a1000c8a12600135052003584c1bc0a4fb60042ac829003128290c12704341860025c664d24b583b9324a48248e4d570139780bcc7104106d069d00c41c901021a048c886700620d4b0400581c1024900a0903c0a30b2ab0d33100ea2801ec2c35be0420422a4eacca1c450002830c42251fe401208a0ab81b8b105022a00e0138c41c62808082404817301c808cc42821050124c9929925908352208afc5041402615c2991042240906431a6424011810c9e082e7e2762080a2780967c777a1000451b1120428580008874634912297c45341c00ec4226880421294a2144c4b2b8000c1bbf102d90b3021076507ad982c6f011f832910095d0ce072c0446b171141f3eb22c742790b8d135e),
      (79,28,5,3,0x130b409e755186fd2f37,0x154d005428625802ca7031318f1000239320ec01048010000408c2881206703a583c2552b2800008923c030074a9860d0118030680221200082001a004020804205b02c00029d8227c63140055004311d4a216049394444d0006324a55a002d800095b203580096e34212cc20c20005003442000404a311176d011440c488b7000008b28006284000100610809050609000030420c951400c8c95501c07808044422040040c01500983f1984c0c093c80104622a90caa12a534204800162da410441131cca28c94814922e40e44431406880711c2282843147c1800cf580c0817038d8806000000190008271290039109401b4920291bc901291d3471228b81101400c4002040620042284220084045044080001e0240008c001c260003402180400041029108160020822cf110195350894870c9998110a8005ae05001a000a001004d4520004008103810048c801021114200080440401182494025d7a9614010d0084098a0130c40c800000016260cc6c902504c64012520504000400400670008019486d1ec3823023020000a6844810082010a58413a48091843848c5004810c60108008342002344260081781895aac11209d11a481c06984a08160008ad057b168a0700880480104404c84012080140020020a808221c15e2f1c442201204360828825c301026190a2a9620b22211aa40bc207130182032463a151859015808040501620a0088080900a0250100802062018496c0210a2002d45dc180c0c002040100010bb0001020000915800288508ac120a0000405288000440000005030c80820b040360809020008a10010082408244021284006004a0c8868cd0752189202820002804008128a2103720504149e36a0109813543c39110101421835080014c288808c6000002610d060a29a04003be4010082068210005c0030000012893280031200109090118040080a0420864060086d000002010044198000491799544611d42136c01f0932010816800696044000105005014109800400a202c000421160c9408785a1c504180a003460064408002020c11040811001a0a80006cf4bf618aae7902d0c8),
      (83,64,5,3,0x26873a80b1372fea31e9b,0x60104246c0282089102028099da6089800382009000ec1a040140414200c04007940a000c81a804010408029c144839860c98042e680102301b012c1608020801508a080303008e105cb08008801021964591030002248a600912280108042137100c280020290102c928004038944804200080000059321140400b1c0382230c881f0232020280a08349024a54200893a28202b018048cb01b500240068080015516050102900480090402c4c8021a20e2dc848612904881000825106482103034811a068a8c64126c08004c1290050a504200180093045c000409001461098b38058514661820030806222048005c1752219010e80404400004170200412162104e011010241190809082801c050b1060a40000085088c81800209462a080064180290c48072018144011000080204012a085509049403a501009840812081018214311029631824412404100a824021590a30082001d122110010186a087130010702404311518a9530020b10804804082c00cb0401408200480d085a50112044001c001a1109a009212250b30000a92c80b08880c8c2128021000018e0050002a242102930c4010280020c0a038442bce226001470c92012d214044444400161140780140141008b0048a430508329106ad42018280020a10ba261418050043004959640748040010400868e20802aa40818a10c000086920289100110300cae6507400a818800200422045a202232020cc4451b8008410a471800052229e44028c284c002ec008e45340a000e0318e8218491400c02660888c0c20d078420036a02808c041c01486848056aa01c082f4200000e6a211413e12d90000200022024082bc3206421c844000103800018020004c30634c0aab7818c48180b0a4020003400218951490040108804340c0400240451030284d0640410c84820208140224e4000a11580910505c02024a6020a24a14c153010404e0084324780420004204e84811128002c00410644440800c0040548450001c04a21028824507ce041b5080105985112c108061011a097844a00a4a81005062456c01024488e260020004600118df00082e50832124c1400e2130013000290004d023456000018819028811000085d08042480504d15ad040004e121830a01b80c91441028001c50306090810800d80426054b54640101027405978c57f4ec8d015ce164),
      (89,13,5,2,0x1b3c3b902a6b59502770f37,0x1440b00140440c1a4f01b49442c00b3482a8044a28c24842c7012620048000038022624011c082213616c1209210058411d0230244ab9a1100c211405400043a5010200020080c0020071b032422305838e008a6854821021821b2900455000042e381c6502c0020c582622e0f64081c85381584c0308c042650140001c03a248c4008446000400006200128288201390a0000b80a29002960802030420a10c00002200c5028643600cd8215215800210b106540349080b834824842683005149126a02a404ec4a08b808014340000004324a300a03162a002b8a1c047001b609c91e02200609416580169024695008465a0c940089004101400414e012b11000280800007408095b010411251801b080a2020c5161592402202002050182a080635000110a01140806c050240002208a117000130112c0004120463010020214008d2603001128489402200a080218a0340501880610030001cda0001416508122c4c10a1510b20c48400e0c00000006cc20034c3048120a31529092000cc010b28000201182220c404c3a68492711202a0680002402260428010c815000100802c609660280046888429c5880a052110616b12201e845091b800001b209158008000a28c8204420450a10749840df08a10100810008091a22180102a0980d1a48a3042d30cc400030206000119865a1062892c590c82a0400c222c48080040004042887d810c97042851421102098a28000800d44806c00000ec48510bc02246b430442502808d1ca1088b1800a0334831a0080400054098400a103220120000b028024472490b2e1901182221c4020000a684019800248425462824090619600219b04000001838010918268454084191a2408534140002d9d00060043008c05016028c200828022014890a44006032588014202004063102410001a4406400074428822000120501b008144028440005630082a0c05020020220120d43451820228086c00c526410406d4808170000080a000446a403941001404100408014982d3108054b1204b400d341483002203c49c836c007101c28ea002a346029062926100000016140080e08291b9012a02b2449450060b210920960e8084960153046842000d425420d98037130a051802200001842821060200834a004a280e8000284e40208a0a4002300001000311080118922e01c0000405321018860190d40e509c0813783a2320d182001a0531c0e3a10000551004a6c20c20420950b288038e0d072212606c700200180802000204052e10001501442180042cea91206205c410d004248241b436422081c401233200e000009002324071a101218a29100aa0966801a11496c0792c181101400681164c3c46fd594a6afd88f0c8),
      (97,95,5,2,0x1eb628b476067981b8b451b5f,0x40c05400221560444000100888e001c080c44000001810001001500102420820d5040081818101500000054a010801400072100591823808000c41802006002006cc88008400124010648884620190601010040505008d8224000c4600000880002905114080111041400810002a005610040002c5840f0014642010020000a70080c4000a12000052008010000871c140c80082100a064010589209200c00f041090108405090008d24020024499181134048004402c480a1014500101242000008714850c4900280000404c088081904804c840442010800014400b020040b005610136000001132808a44d006a80040089501004c04260230029014404270e81002040280900000022013942452800c0042000c06100c1000000200ec1a80098000009049900c00052000820d01c10008018a120c20031820500045082010028430070010c003408001dc0248040106028c1020010812b00a1118c043081048083880009240410584850204010420920084900c0110801148410821902400044044050848040908100411092000812254044100448140c3840202418480401a01008218024001800180852400490200414100880208068d408408041821822c404088a11c001828a040010344e108040b028080c0230002880004a6361100018110424a023515280080040811420821046428040022494008c090500a01800040ac0110b00802204032540359000400001000618844250280a40000210a15201280041584601040469100a0009e002107041001248800000402a3c00e220000020a00100040028200000223801e2a010000008924004107042003c80028044b101040310d41000a40254284200001280a0521108c30004000010004d601526010220080684401a810000c0280504818801492200100a131042082144081000800a54562029210440c000443632900008a00062018080a06810084391604001028a0c001c428881011a20c20c1008108158b008200880414100204900125080c000c001200c2080402c010090c1202010e1814091004110152240800248441004084810090850110110001204c208410944008440180490802482104010205090d041012480008e0809040861018c442806a40840020418a030401009201dc0008160018400700610a0040208510005020c6002182428c0080041c05820800250001804c904800000c800ac1b8020000004180430180021001800a51214e4022000000480a01020040b8721011404a006203210190040548801000ab005912880a64400000364043500681002068011400008402110109900904c08088190100000a00491850947080000212404005140428091a0110009016440c4c9120020125880048501084048410780180248248d04013028042080098141c708000400802500002428001180807280002004021314007810d1a000100435002a00040801410444008144504a00008800003118001220d88050501004040304c0231088930401240010800899b00200300200c11800080e20c4d00427000140084029500000054040c0c0801055820821204005400400040c000001118081c0038888040001110354220015018100000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x85502810a40022248268c03e490c8491832154804521004027198a14007032c02a029a40902000082802216081260d0c14600b0224380811409e000404070088290281480218040942014c870550178000c4591e0005810246d4781492418c00004e904d8800520088504009c201a02032a21584b400c801a0070700e3e00ae5a6a000102d02281c04080110e1a55620244205c9816020a0ae61081001408421801102600b00005330001c900411222200910f4807234498508081aa2c10112a4a0100220018030a0023c3000241008450148c24020009aa3031280e9250410943938100000448001a8ad80c0828001c4090100a884144131900400508280c1004153082240022cc8248004408d00480c00400750884108460c0e022821520020004c420030a0851204080805a400046064048429040c06711001c024c9c8a0218859a841220260225085b0384208020d6439126a0451040908cdc130234041425032b0d14a1608e004064c808047d55002202000a0401809062288002000c001169211a8100148888134027b0a44a44840e060411800035970805220042008d486800003665201e48483242c020ac0a480080443be39421204c144002602801081130848480120200087a00c019090a218a80c0a0900180d94b314089b046c08854502504b00042a286a8036680484ae291410004262cce168ab04500420c00858ec900150015c58e05984b82041240228400440800f801160848003c00ec7c40880b2b105040464104028c13c924c4a00001300100090341c1148001014ae1a9434800c0040220405800c1331470820262892812a09480878a204c411125812040090104862108820082b54330298203006286b09486b0a3006020ca066156a08020884230904048010240d24441190228f0809482a40a48a3202087146641800d01022010018009614ac3a94040009441c16048004006400002919249e418a01041310105046a6808811f1b801e00090834400f8008110010a201241020e90cd038d1d400540049b8d0801821005106a8b4399a3210004144a3a90900b3600ab0a2a10006905205150881b106c88146694d80c004828180a8c228484c01802f08002024009090864408400a0320011419024214e3ee11008009281a8201a12609093c02533600000b095880210022500874d60000c41030381091291286f201640888940040ac424b4400180020008a230480c0102800202200555f10080993010038834294586a605214101620641d988481045102b244e13582008210e06d08522032022410acd08c20289c99201c004473018104a10901303100012d00808102450828600211900020025420a20381831084108857001001809005881100092099a200122086541004180a085001004c64114108a80404811c000a08180da8ac000910000040e4e148410524b80a46062ac8002012189405108041200061e20028600c00220040292a44041a2ac080850c9162700978448022224410049c00066500006803204400c21081400408433a82820340c9d02112023552c3844008101c0a205a040002b2d3a803e380707002c009801690d422a60202c021c801050880250008d904b9000018c124940f15b12040d0003c4d118000f405507099402148100c200940a04a0880701010003c8144080e1220680314185832408342200a08000204812ca02a01a607001428cc720100425100954260c49098493e018b2092220012840a055080000000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x119a0860e00081068ac10049c01814b6422681480540820a840002c0100007c478450002a08853140099845341204263448011048096805180010009e04890165600c5880010002220035701897c99c238050a12023c2020c02000118020a43c94830110590810d91b219040050084b0145818100400061be40083121c0008a098f084126040828e025002c8006160202501142c88a8001a0208aa601800609008106104a959185904343f806054200390046010410110a009a0114858dbc02240020038140808408e4902550c138002106103000911049b09230f96109678401c908b000a0118000530b640500c238208208117002908200a814014574320020e020804009c8192167440c1008217f004218810416283000400e40e02b3b88144800004289038102342224000411a201031024726298214b11082428e00404350808940a01c008223488e180a048a0800408462215a8819804802873001007b08555480a14009118104044010448f44240d5820248892009a128e6a8004346080101000b00804d42143a0220441e81242a0825c0031888c0284092a0002414810830000c14358dd6108080840920b681208702802ae20620341e011225082108250091342380411437401080a15041002c019196204860010801269242b107006516102011808ad004443238408844102106822121218c498ac80682004442013a0002848300624340812148223141188a4a8818002841d040214304888a2c8b2800aa00080018a8681f5720029004014840012a180120019801613600540480432c125400044d076560c003b010c00202400148021204090c225356910710048406908002081a830b4604002d3427414281019a224102616a04011845090388c02410241521428507c230a00010220032c930206e00a1502200482426060006180072842100eb2c000362602000b0a04018340406211baa580c45912109610c101802008d2000230088154520c091b111205026c4068130922008302025081208103888a1021012487530030b008ae1404500416336020041040802c94e012440549444c1340096492040d1a30840005c0802a245020240081851ba2401c77a02001a1818150680081110a430246c004224195020822700802150e8a0864020a07014200c00002c108912c8a128e88f00803082107140380100b86400a610408240204a9002610402673e51443014242408206614301030460894240205902156088101248560a00419444a4480a412011189051084254022108981180594b6b60f0202e6002100000040840a04500081610141960e2092490021102251180818042120de5006450180b50020363981140900418194c00506718338400400501205840f60120240c2109201f2208424202100c2b51192440040581849424450c2a214400402130bc00005510110098b0996004092408d20021606908d1080e1710322018200bc00444720054840ec904c404201c802800c60249040600e40d0404d84104a0240404424504045a462200a644484c020308c10038025a8a02415dd311d040000866300a010008204050222044b10140d404210ec0888014960000916832d14820d4844409c0900c0220108754a0138000002b29051803d1411160415090e001401d1010060ab038804308028031248828c8b24808844a0184ec402804241030027001503002010e230029463884a200a2085024338a86108010f800230008004f1a712061d1081120c23818101050a04aa00891034348116e42038000309409013125880030f0a0421111302001452813304011004c0130215500680000000000000000000000000),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x13c993544910110101004000b08402842a0098a22448a2880148421809a50201a018090c3c400c0a19001911c018013863001129014a25620841b2600840103500040a8298018c2040444382a811010624050087420000088442054494f800400040961a84258086149034803f94010201b080d110088a12040904880246070658108042245c9a34490409098d0421049204009201900400403a85d010256548822418040801bc304b0448b04009690100426684406411184430142c80e475448008100230040083a81ccf002064020cc1100302012869202841b428328020020c28091020a8201620420021604b5200e13d4810b240090a14003a1441001e00104981891082588000346060420000514100103805590f24a824133009008269024a043200a8040888301c0a003400b0007581658a40129445100a0404062d10280201081d1234b000836000181364414c848842090185100a3020704400009bcda811c200052380081b0e020483016002420036222110c120051c8c70430150e0500200600a42010348422262309104988a8ac920831000e24902a024004040020680694e800008a6828065101a18189d42160a11020044080c8090842312c41038040215a2a090151015591800ae08028064031428002015f171104309e088000202805030f1111880101910a8984820048814048000470960124bb00189c49a3604810060104a8043004600d06d00288340120eba002d100c0131704050805206508816c78103003100242406041884a88265e1104d8008e5880c000001004b103040910f0001c01881608f402000103480408c90434c60c48402101002fa82f2005008204624090a4934021208068184e0808502124264424b12012040a88085a100158140437011a802261003c5b2e0a0000e062e201028011200020710809480e38004008560944020b2410406411880c88861068a100844514bd4d260000000812b440180a261c60200800409386c4012e0048102c0c9004343300b0010d609c02a80c1004a024c012060b6c3140e10115000e2900804040482a254c94a40201184c0004240089013032990e41020012440cb48100800803510056221b1210020a2044a23f0001402c8404023c10c11001a109c218a0c2a0840a8450c88400092c020149c308106c0055128914811530020a00006f008883083b8130a2220000e8100815000742f1098000862a1104040b010e07280504100180a2085443a8188382400809030028d028040104200212614ca9000413354c8d008201601c06268062013120204a900048732882400e6408400220a1a8420905054082230c006061608440994780180440084104800e9014388004250200458e070600c82010580068000174341783c1393494300100200810c44149208ca8008410131150385c0004320044083142e40202940232e0080812300478524210a02120030e5199004224ac402a508000b2010960954502002c80920205289240420180ba300cec0500408880025445c082320a221800210522a241a09002e7e00200a006060604409485040304083083043019424525c502088082066084888814111a83f2025818420004843001a60a1f20920040140952431a008c0800014d2008c0818000312577c000cec2018062844401c0844a508408866d007186201a008000b208025404aaa120230849442023102020aa8220824233500c020310809088b004121450060405910208b2181a003000603405888805ac4201c28321a410a080048212010548888052414500322c00605112408c2308820a09c9207230020c0001822005208835210105280a01ad808100806a0018c4a54a28a2112508804780004203b847842085050a04122221410e8204698a0090c8424487240000c4c81884c2020a001e600094160914012a2090410180298104101311412504354161016d0ad438602300028040080000000000000000000000000000),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x400078c0201852c33b0a440a292902c04c44000021406b08000001c040822500182059ea027281643830512000910213101bc644381e5043494819824000e079003042b6a250008082400100422c00400d4c80934832a8f0208c851c200428140841090004044110101140047240022564030a0008e52a5d1434888011a1004810a8884044010010924a4a03200040a8800610100006690b12015110303e8020049227040014088a00200b40022185000b020014100008044840a800a94c2fc040500890642011406b08253b00310461800a6249105137a20138608010009c09820404880940101238988041000102000200984310881000c4820c20049c300002084440000af118846041971a436026154604d922210190407004a9c082108d186b80818049401bc2203842401220058360810a0804001000c50400842041c008100230312402b90110214c4002b300e121a14b089806528120d424144157228404407282051490c00c14146c5d0880408e1080918490608dcb420511949c72086440c004ea0228410a88280700102001415608401404080c0c00a2844188f002832f506142214860210005000048210062280601128044288044618400409008110520ac4341460d0002050a4af8251c48000242c80c097268310350a06a20300031b80503a4b0525040080214023100120019320438011e2009007018b09c53a818048440060020014801144412280200a2fc1004100038008140004c25008200048906804000089a4280310418208084000008a18c450198002080648abb100a420433206921d00030d814807004040040040d100024b3608b40c0810061106026aa42e8080c0a416b11a2089421045052020002149a01000204240834244400443d1b58300e044a0072248886256b208a02416800c021911320c000782000200822001b20110aacc8800602c0411100008400028400f21181a020000040409002162820050724820200602034004009028009200a07a00310024044001c00110120046002f028024800a0480100160203002020927050020a342004810100000202c0c4278010a000108000444101a03000899aa844026c0022080200020f0001866444c201800b412028826b523088922700291038060d6c5e11001012160812102000402c942000202d051042148822c46b412818080ba12ab2030443004081816883669000045810010010100700940d861005c24b0266102128046ea8930002000cc05118c28800001080820c104600a12c88000100b048900020805219000140800e000410041fa280200a2411144009400200300910900c0ae51c868c070048023c000e10264c00240046201420080305250692e0500ec60006022b028560460b27481809a12000091c520fa928502000583141611a8250400804810010c311008a1100a440300a2300420900005000420309432143057a60a00788c110a28018100810140108354140020400700a48a8410a202b9001811308271c94c4502169d8830490c48084388100885d1b1414180184945020a7011010a275411412158240a5300c886942c2438066a001194204404e8012460620040801c10210801051800400100828408360d0022401290e0221ec014900c080eb0c58842081ca90070104c042224d9031543203612c74c103108c47a8000101082000061c900218209180040884610c80200020400041008c8e2404014808901020c81c800400832e4022f6450449232800c31046006e52086b014402130488050101f2194a800a810910080004140020680050c2200168020028881400127224900200be0604454024684b2000040430008a810002602929248400401101088a84090042c4008c96145d2a53880028601352200107100144040441101000484108150a10021c509882078aa6096480915801001a210040012080800522f6a106004f03800120cc094961053c0e1131ec04642044800245060e1340a7202bcd020c0052208101400000086b01420000111901a04e4a2811286e61a50c02018f000108ad9c60b17a4ffc97a3418e6d44),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x2020096054c6c480000a5010dd012100010000324d8004c43cad9404c071480230130043840004bb410421004008280842a82228a1c9041c7c844512494008200941840260310c02a5484410000923e28841c00800091b00e4853004218181a02010a720420206202210a930801804a91a1429068025ca00001800355020675410248c04e04904124e0002908112609441008a400459c820622044748203bb0664300c04a840002000041200514106824680824520ac04980210e051e000b704120441c0220e0008810a9a2000c72c9c10001a0563208681200100a50108232180e201c4d08008c0e1a0000910196148004401b040051288898456110a0a84188212a00860480b0409452580844c00c2092e1014000635802410d0c20404c004040250a5410172d100490da0b86406004a0212110c080ed4800090100411464a690c1200216c1009222159514005070401400004005893051000a30c942148a8090e204120020c48c600622d100924e0501308048881849014e96010201a800900c215080c40fd00020211610020c06162068432206150048925280a823830a84091105101a200088307004480600300805c1304d11c6709c10090251202c300a0006a02624510a44008a80b108108014268a20054041460908000b09e009d20013a8c01602524420005150208d020202424a00859ca04808026406327000018c2203846152020092c28482400729009006199088218a50021807600a60c2140520002088817808c0414000a1689a010431d00c0295a53804082864104210420840225421c81220c880494008a86288480010cb1240205188809c044541200800c324016518211d0852c002500201248ad211003a8211b20000404659c4e18220a20906800c20004024066c24088010124481031090e2500cd140048801ac1090100cc5044401013268010400230015a40b705032206802824d81241c82462600020a8080da0804b0900a8950034004a681f01000e024328808100348618210044421628540c08c448084c31150824c000c96a308a0410901200524d202485100d8803c006020a10807918002ab8c0001403004640908a884813100601400018eaa000c4f108428203001e008d8045092025925002404841028862b49800192085046190809118818150a34211100420c30960040808a61203800407c0b29001600548a8048690082d8080a820003231209c1240d920a00b022605076812d400620010400b264042111051980404841ac008900145980523848460409124040088121b30120100021800b048228220c391cd3101000026c420ae004425a8924000052001a5085c420c534012618018024151101c8088c50201246984000908a30a8801490089822409c21122010821042104130a08100e52d6a01805c610402c8b4280014101880f4088820002501421832803700c200528c20884cc3004804a70012090a1a48020254310e02218c00007063013200809029cd080292120203058820545000211252034018ae40025c803c868000848314101500228b2140084084680a880112845123002b00028061a02452048041c8731c4590641d008060030091007060880022c0450444810a860e20a80a5648900543022610b0234301820041442020005f8118085421804800ad0204034b940490c08890086405031248045a23003189182002410238480a8942149862800450648d001020014010705001454d422248041b420024184b293144100404800095b00818442420290030130e82d8490445a7404152852010100190102185841200d6300014043a482180191080d25148106809030802a4208c102828443510c888a4500106c0110049434c04480002c38188008591c00380c26208405280400240b08263502c00041c9a7180022ca8408800382201c1102410768003c50384200c901a82512080b120b04145002412000200010a90180613306ee020961102230209cd1001288041148324c084a0003924104903901892041533020556000c000029d200b04a142c4a900c00864a8422023020210272840202c0c0c210065093806c48080801c108a3e2480004110952a01846032010c148020801492451109d1c1049c28a220aa1080a0801004310416e900010e1006406200947011014da9e119000d9260000400042405d840528000091b19503480202258a17651dede0cc1edee29ba1468),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0xa582d7803222402222b505824452288a4613628cd11de0020d0c0c861220242000210044100300220010808710471076103c812d142c605a518303515608020081040100d04041500905401006c01042000004812000301a8180080f80800eb0094010808008482514841010820101b60980a552c0038cd1899a0470140210801590266c2b408c28af81a88ac00c00804021801888010080510a380010811a2210e6aa0884c900de4246015924c020a62000a0000030402ba4002000052a240e9e0e0101420ca1d0124406146f38070880c930080180408060020040904098d885479031080cc180c4da0061c1486d94a061e0a244191b845088000740d0289088c285f0281073418000376965084220233be100a63434722c45102840562412300838f689128789082a198400c060001880842342a0014040c0200180a6205ac0c488584298288e2500886556042cae09025c1e444488e0c2187841020064009810040c06422401000008880f004636a60800004600000000088722129a47681060038188da202068ac8492c210a8d441d6085c000b00891a2e82f046120100002182100240a0208400502c381520404a0050430500084020814800240420c00802180212042187040060046940f140681938b741000f01a84088700885a442089821c2024f603afe04101894f3e1184c8034215400440e981029c0000000404486520901008040215430c40ec2c900e0405004429bdf208e488121504844e085068263a03400aaa1246b88128c0e82062d0d4dd48102204c140d9900498242022041835a6e182565028796241aa1248520026205e0f51c404129081149080008850004880400a400229300140088000940680042100405b0046605617297100589463004a81444116388b40620316e5208d01060601b48988e400100208042030c400262018c102081981824706e54284300a41bf00954901204400100401a008c001904201100ed00480216180000c140010000302070003e88019462897040455019edc26201870800001014051444140060200a820210963510494b61c00430da088baac015022069e6121516400b203628200d608368400018009c2802400045000840863820540122c440713090a3533e20423bd00800420042019810844404c2500811000256090422010200200804014884032802804080802c0698247a02a40040000001488111042018001244200099201005020420008044402011020221010ee444049200180600f00a804800040b40000c0d40a2c18382408004080100000302801c419000552b9000b660094125604f9510c4b00501118802ed8a0ac4cba005290042483bce1012a62aea4148048150a43c802030a08101600000070004284801c99855055c09016a30f040800730ac000400010500890104010a410004034b4c80008000200018001210c89c1384284c20088224080090041840008362440118085670a6f8eb8200742a1820310082150df28a0b110248404a00290e8a1d2803b30012c8101076226211821c4a26b42a818422888b04824c3b450290ac099868a98c605080564204083c04d90079b141426da19a27280a24404e14310052094388a21a6b40a4120c8a0c8402300be040a0021140002a30a04422282100003b160418ab446e8984b848110c0082249100049010c4800664100104080020c240482121104900402208004042132082a8c12a491347f002032804180b84e24400000912008040480008a2c110081e4a020c8195c40fc479c8a8320906001292029114093724419d09080091ca43b03202202800a00c0590590003020202005045900a140e0005a39c7431a4206a59000481120150a04881000812808124014000030a020400e028108402052050b0a085a40002e9509201681c8bc5b8813040234804b2bf801474999824c0108700020a61000020964004060080b008240c1010a080090200108081442a28c0500808861a471c0000008002242c02080010408004011403c002000a80500112aa20d8990802000118380910802010010048c000a1eb38bc064a431500b00a90316844c80400100620600401180030208100000a0003000132201301121090219a42942080200950020002004248018a142db301203063b2673c01508880120707885ab0927018e2a01200120a5b04214016cb5634030401398b1430028a650c00c100074c0564004800580040a00100400808814000204950244a02a4120008e87211c1160238d009095bc01024128a12888386ae5210180217a3ad804120451460c2082011110000000234d010000c08100c28021884002141c0810040121c8c01e09062b8e84032009c41861b414134004900108c24200900068220040222931200081461200024b600000220004aa21002620840000c50001441400410e0a00014400204488a8204208214040118484201010120b0860001c000088107a3c942dc101330430c44c4804040d218801204020200c000903a3a080c08010e50811682238041b8c59604c11d842400492400000148003688005500006c402a0c85ee050a093022184848840692599910204404d001400540069002600000cc000102b90490008006802800200621da1a014120880093198e45492aa088c50819580e89082842c1601094b629722328f032452228192823a30140488224d2001e08081860414a0105240020000212223a2618408d65505c21008984661c1032224030040401006004898132000045504000040a8500440842210821140080000000000000000000000000000000),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x1415008449d01111000962048401864426248002013081d008b2a2005361e00042801050881851800800680052150a3524008038108880d0361440a240a100a410c40200f40416c004504e4b0490004008288148018d62e1200059210c80410501d00e280241b1115642a010021801442100014231e24d80726b40004088808001240428a10d0200141054108220263450321032471434c422000c0038808220c446088012880c2201011b88495850003400011a010120a82004c2d2008a303020070429415800874c920025b002408c7108004000682a026c808040888e4440000610d1a34170080408020020a590601240e01078ca040c200d0000024ac1b1400428908a608548900cc30480198281c024e934000034280805050200400031f00a454d8c083029388120601c8028195051010886182800900400c4c92c804044011314904286800ee882c22041411c042001e0900100520483025901402b2c3103804582810050030c4001a21aa1c04005a222c014019600a58c402c18d821248008442271200110a00500470020102c0090293042296a181b22c124401284a4622006848a010a400082a212a0a43183064180250a00440400488131a005a100828080e90094400819154021dc20844249140329130040406020d00a0420491b1050019056b401c0088160d83000488311924062f000100162610882981000010489902853996809c0902000001808b06f10100260108828d004a389080a004088212000820520586b3721050800dc6050aa02a990008000082602c002252100612180c01260831010e084c1000808540484310609989a8c030c804c80cb004400001604927a0102803114a1014091053604420984a000490542602011011083205c601970003210400318d201500160c106089a082105900362801810120004822000831a1005081fc6606a20226108903809108590a821d08240520084000806207005850441008404893888230a044403059004092304020d408126a40901402392009028d942011402018a4050080a09084509488e000a0a42eaa410802202080000500062e018c520080bc78128210860042045a40400d80b28140071a20012304062255020462150001d0484a012902221510d2280f03d100043402409290008a01812914804000000610844919c5c8430250408401a18027341308301040018d0c20182304102904800d58009e5802461043008d32020280000981020014cbe00481167400c21050324a000230a110b3000d28301409284380013908ca084a0a0a6422425800008072b018410990420210020168205804b807000212841904a4820500c067215100804600100222e00522c0446c8004e4c01900050151480000421b010b040402f55200801002401c40184360020492a682c8e00b2000866000c018409c1c6020016406401160403020822800ca9088301547281cc04808520000a08002801005478480f1a000cc41a01014d01010d04249003a080008a21a0ad26408c046b820078d23021844d00100000408d10d0610f090b600404300000016a8d1e00520a1047a28040a403028070a12800123a211081814503a41002689a224420a1140130b0a047212e4446210000824050162109041a4012100600403d3520c8281113004002520102848f88008093aa86040a0460a4008100471220804521cb8004841020008f41061405bb800d260004120b08100142050342104408c463084044e0060853190a818e26002540c0c6050000025150104618846100089092418a1440494d0ca020820da01c00a0080a96080422460014e0098a20c80803503820891020804401d20e06202140400250c04aa80aa32080612040051c252a1c4802121485104482440a0028051101d1012081800005e570900a35a0444720404788080818b60140012851500056810678c0204008480013b11463444020118801a7124001e804302843804402168180006550080809a4381d8523001120100060c01ee004045c56000292bc7c10800228c900400089808c0221c08a049c430434923428203000030600020800091020ad1c4858006288e022405584c800a41f0080d020412026056324e000c09f9105d180880002205000620418082800900280e28332031880042aa468114e80632188301b80c91004180420806901050000041229609e96080106a411980480400c140cc46000646c412a01609b84041a488080208089160000423428b002cca1010200420e00303242c204007e08910680ea0020400a84021820040a0171a2182205010e8401228a402512446000620a2c0ca03280240a041450400246420ed082134110418029091206c078090490409945104200004184343b528480020d11001831040028202a0291022701c281e08912619c42143a000048046c006908818000400d0800856109a0018840340d810140cca56501000102284040142204a6618202a2e29c400c9029008008af06114000200094800a024242901c19409101d0b84140302180e9080000d4435004192300284811300928112202284a0914090844846002ae4209022500c4447498600040080042114658615000059410c0d581424011001410381000c420c1400c33941954820184401071190303214500b04800046054080c0d182a318021ac08402200a210a4850022a0412254605314058280241920a60001901826e00489098406845240c58421981080001651001020935428824a821024540c32000800463026e81d0080660032d160031c8004240c81020d4880060220b108000d501168e6459200aa008028008608222d099027200c260110018a0004414812916040a1208a02a800102002b369020115000ea14b28224000080c9868d0c10001424023a50411c6482458048e40c103030b00a11506109204080b31801100003280bb41120812a80cd80101c1400225d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x1009c21446000512008582028888081500006008b056010264242520002004c8c100222443420f54000980464a0a01021b32e488020d82001011420445082860290584010418a00809421a03921e820202977808a941090b0c2601660100954644a282823a5824e009025140004403800c4002019010e0481808812016700b000220c008e04c010085100201b481b41021001428020c4008282004aa70130002100230ce8ba051202370c9044070340005614456818000400121114020c8984a194836032502204707a208e0020214960a2008918d212950784a80004c0b64150028184001064044a08000842e000975212418044000a00025013460800230a060025200381000612a004d2d40009140200904841b02000500000808938012096019284040880320005344380851442042210240100008089856708108104b01800004a850002c3b3127e20049c082000302ca802921c2159424a3f800820098112422018468786a2404a00540014c000000864580c48c04421630a432702621539c006848500405140980161210580e910af24610216f00014304128a82000704350215a0209000440110208320cc904fa0192320001010487814638a2290f089020822944b2c04e10544c400d40c08664020011000700c022a004005248a8841a030e2900c4d115820012a543408742649804186885a0024040002029122000a0400b56028a1a236244c150802980914068800092cc3288801500060808805024111210e02c9023a41922990602010091aaaa8106004302482f140018200208e4000a0822000418504a08c2009c72a00a8bc34e07001a4002408909808034108020204c1460c0140000a000050a480b814108010348de04040408008229000b0105004450d623008c0105c24483101524a01000c02010007010090200314015143c0432d77210002249254a8ac494822148120a059098c4000400cb3e621a044d0c60906130155f0080a300ba00a08b193c82280281448044395504a2180b411010400241b0808a4442808206c1408081ac91084a1e0103c24499008310100ccd021a845014a310c2149854009050980cc41730409f4a0b0000d500c4b006010186964d2d2080a45804300ca2ed0001510c842911d04604020409c50a384020021003200909088e3101310218000000d480401c4c00300418b30006c0202648408c9dc3a5094c0401001410094149048241ff100885a43a163023410072a30400f03601161010aacd88c038338401d6a1090488908380901106c8c1382ae4a24b0004190040400c1b069214c68142810070726000108000048c208202760362188835c21921310000118160a8a8ca298a402510001c2370998428814241ec84218200449041b9000101c00430104a15100050c105000060052259092065100002304081000b460000a12468ca0488080c001088c280099c465000330b100718189450b2420d4408043ace0318a000800046008008800000a003041343401499012180080c4c200891400a04280d840b0c04201060000210cc01f00031410c00121d1a62272632110d02950400a8403e0ca04eb2033205003220a8700000601602b0c1001156244200202500052020021123544004186a034030000070a82260050266026b902983e010a801054a05844263272232c5c24001841460007c01984200003040210186810d80a10280144880219180800c2404c9401616410600280000088008031000080028c6039ae10081158212685148c0c700468660005311cc800a188840018080890298b124280003168004081062000045302484d22500300005041850004542904061001c040004ec104910020c2109bc121408a10cc87621c0004520128ca298a8a8340c4000046424c21d6088c2360372020821890000084000327070040a140b19424b06c180101004c1000692293aa0e4189b0440480e08488904842b5c010e60e0188d9aa840434403607801062a700416206342e12d088047fc120904941480414004010194852e1dc988109320201b000668c100600191c0100958000000c20464046388848480260042002010e2851c81020103105c44a10984540005ba29806100d1280825a5934b0c0403006918055800068297c81067411980c850480150c94218462940510ac205998040460804c9121e0403c2908449ac0808141b02080a111288086c12001040441680c2290554e11009140a00a209e4c6882802e806280807d54064304831859102c233e69801000118c84d028240942209491a8a952492200042775a6101e14540146002048040700040201800402925404609121d04018806235851100504068004a2080081010103d896040084140e809285000028000140183141902020084160080c8488120012c00703961e8a802a71c80218829050c100022082800138820020c00147a092061003040aaaac4804020304ca24c12e2049a0384244412050088083000540088a619a480008b014480ca0085419123622c28a0356801028002244a020001012002d08b0c100c932170816152a40020d44591804a38602c108a8925001002a2018070004400201330818158011915043901a6914a20820488784a228e3140f0904040002624c02f9049982608204401100048202d4205610700020a8a4106140007b42043127a844b80d04243400c814501005090b001ce5423207261286342110189180d130800000194001500290122b0f0b10c02212440c8020800fe29214d421c24a00a9a060002081c90023f2466e1a00050a900000c06904084087350c8808000401204221021145080e11650002600881010a4c03482400e4880800005000206c10904802014480015a59002a4300040e00252003028620008316405200028001100c12425748003a1080008291013040010c0a00541368190000a90f054a4258c488022834942020038822f0710220526036094c290c898201444240010000c0b51143500016070110498762024502e8b9862004200064072a90020a080118200a1400420416c096c02004508040190388018220006807340240880c09038404c020011800e011000145204803920d2e20a0a29131548040334032186848414a880f74a02020bc24e02c214808028c104010d04a030a0851102144040020d8200893a66c204028293100c80015782161122200418990020002521213204035068803000054080888a020d080245000311421c80400000000000000000000000000000000000),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x1ca0514427a0108080800600103040e93018ad0905004826a6b2000221a00c210085040929d21889000ea052a48c0e00001000814f9980921000006f212083012201c00012245084100aa72848103240310005a040014d890658b00601428004b2a8b10301000182123824e40c0e0208244402400086041951820810b0110384089481a04c8783880082044819882c01609ac12328081008a4401108410c1a0286960d0480008051112900445d0040103324c2118020243100ba0014262ac004841c014016100551898094e401100a1a00159090840c00530201398002168584080c8018221a2b8820512514a00280a0312101870881c001051a4c80090ac09001201625101513320510011440000890cb8c3084210a0410c04a2402080c5b8009805040e4041a5184080ca1053021481620092c100580485804014500c150010080788045288a171218c2a529c8009280054800c100020a003212f8200400220c01a10809003e14390f8492180a44361c604010ac008300c2031189130001810241b1000040a08ac288a0dc0103101c0c944304040d1c010594c230510020044a04244516401008218c0418141c121a441480008010a3081085425c0605cb6488000168142a00448883101f0660012801ca4040054230409992000412e10213920102a00c11281040881550a2108405212e19a00c400d8000009005202102052012c0de820a0a039361a00301510098022211c0485027e9020c002044bc8000094004709500a04c4d0281064003ae0c81caa803008d0808514081c00200080ab82103820022487448283224a4002220e00422918900143701150018cb40040a001e0c82011085188290ca0010390482048c089380801824a1018ba1c28c080488006080014850074063848054803052d05200151019040084400189014482b30424a4180ad283080c910002895a50024a22d2104005140840800500310855440009888857601450d000c0b20041c42980818440b230860510641c19000042082218806de1a850052010a20102864008610aa000352475a610010091080080006000998219590080f804840f00e68081008130019e102040729649408020953286221805d0500800361820e20892a040200106184e810008053160400e6c2949000899b0f80402f850600820050aa8000840020981222502c440a02513886417200a0020080802020c444210050240a08b27a06482328020c90747304502081801a8001400a3406400c0d8060400c224010220088a10fa29f00204e188d00105c404090f4082150a00106060a052462101f0090280869c4021600a00e088c040a714028030001a0c051812a01c03291331224010b6a2201908080a48010043144380080080548448100a6b3a600061021126533040442002009238c1c0886094004917006818041c86c22911ac02c200020001922898405a002089218060028388905820163041084029640c06050402388298002292026300540582211728823102c1100822200823010520050a51083d401e04442125400850a01004490c205008006808d43a40ca885d220082a00222a112081201004918864d6c086050910860121a80060041408d78020c01002221820411c40200018a70780a92c914891020001062d8384e04010222074006912500105401f8d1005402041134128090818484000024887480928408d44c6022e0084154080f02a800100482403d0c5292204100009400006e4449502243600d445c0228091109044a01143100101648490a5804142535a102000990422820282041dc4103220c00006d6c080602230102492140422484330404042c00805248aab09112201c20002e5200002e0500d2991746094020801708114200a6930a8400980488049108aa384028820020b01814c18100721021110a182826a22000010a681004246811119a0a40e883009220138434001c8524c914401c30020220c041188746102900008884125050c20b8214840600d8222220000fc4e4020860409224540122355000301420c86a41010882044401b0b0000008718cf22008c001891850a08405910ca311004010084834a6c83a2000e0002a06101a25402102081741b28489110005500148720420608a1082012f1033010b0421005159900a2404012c0c8918a004818c1008009820215011c00102032016818138634a2a05140440030404003e01060481901762c46a044203800200003a3c50890c089028d8101440d151800b0500049080508908805760000146c212080b02078150853c01038448404c114050ad49000d8806510200696000400a40920c700aa9420e842200ab8000060804a20900148500861220004c2d298c0c940ae9930082804410c80080415046112c440201204812216403800341c0030bd4618800284a009202a21198094882312110080ba00801311200080301018c86122c414d0291500a611824001e3100120469c208400180f244608020005c000080404d480e1670e41956718b40204024a801240661000b48100109251002120ea0e4291a852104050000001e008803019030080290390a8c3c16181910068165a0021098100a40040409888b02124c020261c1a6501182100002095028c8421d2080bbb010404106021202520428e00012d10e1013008602c054cc0458840400d82202803024310040054c22401c03908b906128082c001c11200a2148a300c010401a5b92010830a09608c060a8400001ca15802a181150119b0088100712000130a82358010a490848412680834084045c0032c6204d05010104002c8880f090260141049e9c0012028108024ac04458402c40a5884429010b20420000026b20316005124d8246020670014810002060840468201005c066640e092386301424180346504025308809440240585008c280ca9909282609f100088402e200110400206110c04801005c0a901aa01c683000ca0a6332746082088040350000e24181018401810e02620e002540a1480105412480542418014b42120412c0403000b388e38410400300800a440110020502801642d90d8892c80214224241c00928301515021008422cca1e283200410064158e6440001203804031811040190a10880d10462184900c30590809308497450000002a001084924002d05855c4088c60c08097b29011140000d96010404033000c4540020010404050ac11784c30c88100180040412663101ea115600098c804902416650c450600c12800118a10c0914440240020dec06020d21410111404803084690a00428248b80024578403011011a004415804090ca02ee90011c9810810004882191830ab7730c190a4be0af82daf67cf3112af2),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x450212108020042011381a44601141484040e080f9910008041401265128c1441118c8748912080530e2a8026c10940a40928c5160a0314a100317000c061301205082140851020400804012083045020c016104044028420c1000a0e8802a410a2488100c006460800c0852000302400080302203d00084242098401054852808814453001a50023001e7446194c2261214209020080042500a002150020e005640810651808a597241080428840408982856b38141c8881408c5b50d28df000078000821a3002010d98900eb041a1e084a0321401028208d0c9067018246451250116111107818036a3861105450901810285b8c00882028221272442304002e659186d3093215384024448920f0144010630401360e02405a90040120880102c4189404442180080000044102eb5b02007800800001294351000098a844220b42503030d2c4190262a40300a40800068af9102480c0902260420040022044802084902200081600588000400121e4881026a102c032888e2984102880120026ea3211870191809980a00a00a0030000a380641108040a601c0023d4211040208ac25e42450426c10003d46811c21a0039004041c00400002e811040600020400d01088120540020249020901080967201001580819405048082240404a4c080108680222003850190009c01aa2bb220138507620c4e1202012888838251202010004c2000b040080400120423134844631410000040c02114046180160e10004000800342813a105040030b205144048a00511001880c00418048e011410012b4041204310c061bc410300110208fc8418ca3a8043880008120b0002800828c009004ae00556495ed624028a00000e22082260017841088c840604034102008080c39080a08208a122001000a0911422002020812349180d0240421200b05c01480802801002a8e0100180049110a010b124b08618028230c85cc088540483121a08808830258086008a4005a0500108008508d029704480f274c2050b41121059003530800082410320001db804a246264414061a049c262450f0a8000200e02000002c40720c012120a20c4200e4020a1980210461904aa18243082ed60c088cd820405624635072001fc8e00404001660c0342600c039010348080000402d08048a20c00155530002803002011101092caa401000058518409301200248240a1108000008849009042c04d0b200623088449422194d460031043b2402220d2b1a006004804924000290048002030dc12980583ca1078b442410100c9a200008b65b84024d95b8870100821808009b11040104006831695038700c1350688990006308c1442c0410192200100803110003480288901120661080a4080c08a8b1100100100260202022463419c4bc5091e919ca2100c011300008409008d001910616a3006344a4f60035c02281002a060ad2a2a141c11150841002400c46606b15281416b3028d80c99482030068619418001b8020920244011760a81d3004688221d2c808508194624817710004a0490548052802e062c10c46a000007a946020001106d58014042000938002838031a6600416448301804a5042022854a5580e80040040900000e20340248800815c207c2408201035004b00802350c4148501420000088436c49440163a01102a00068950b0822089b8808830680a204017bc11ce0a6884c00000b390048201080501010a0d01940050285620044a8a80a0a8081aa0a8204020c000004000098c8440a024ba48300000030098492000308200322084a0107a090d050c093c129588080c55201a9000119d2388d000910e19da81238085000c478a5c3104850c0a215001c8020610ad10009e0148119130121c82105100a00c608400040809c0c0043ab4346280448009800224723240f087812627122000c8009100a31616ae100181cc08100010831802804504209c240644c409401c80045a84302009c0054228185090461d28f118005080e240adcc3844800588e25cc40004ac0255180808d4a41e48185058482f04029082660020860002490c8060000006092e9202811098c800010000018201020a82ac080a8280a8a91002350a050014c05828404050084020900466800001908b2839c41ef40102280b0608808ec88220868548b0002a04402e34011491b610a80000214050941185620080690056040208121f021d4080089201602380000481001000b80552950a2021052900c0609134100332c600e0e000e48002101400d5b04400020314af000000b11841a303a00a500950490290004774092314c0850809a5c2208b10065c0a8374401120248200ec000c14c30b00602094c980d8a066b4140a546b03311801200410854441c142a2a5a8302a0040a201d600379291630062b43044c0058804810800064401804229cc4bc4851e91cc1e31220202032004004004468a8818081280843302440488a00960004460080400224c041018114188630004c88b056418070e054b460b00104010446c80080c208040708ed4d92010ed368800022c980404121168f0429e0d00ca41d86420009004a0001249009003002c6a582220124e10460031594c221491088623002685901a11480490880000084428120920024064810c50d00004012a9a48404440200600a00065554001822890085a010000080960404e018032160181340010100389fc00270563123501020d98881835ba086120c2a904c3104200cc282013802198228242401827011a000002038020000a878112321c902c301411323122900edc000260412080008656004d04244168502197278091074b0588508008400502d00128803080d2060880802c2460901508819d098620a00c30869246844284449000c004038aa00400a00809401d068024210120580c4962408202002214448280040022428820828084e18080802041601030109808410f400322082238000028a01235bd49355403a90048018a0800a0006824080008e100ae098c109f8820440060411ec30184610241016b4004144038900c1001808c0044500289011450268600105042e40a1600080010004383400c3101442018100000414631109646210240010080106800219000402024520e0888a4020243818237050e40226ea2ac01c8004c050e0022208b0840081929010122080905014c080d400402734808404820492020015024088405801020003010440ba00001001c101004e002c21c40b05e00041b21051213d21a88201044215e2001c83281008441300e28000600280280280cc80c0c070c4262bb20024008a0410ca3888a601a062b2040893c2400100008d003408002204908200910220010021032204818092044fa8b0000012806012a3204c11a5860605216822110a8cc00045614a400000800f00206d6ba0411000000800c21110148c11a0400882401004ad012028364010630401140782489112010e54264865b0c4d33a001062112724220a02088018ed0a040c04851504430e2b600c0f044443440524513120c073049858820a0401426029083c2c106b8048cd84020062c208000f00007d8a5856d188140889c140e6b50a0c8810108a100841274d6880c53040813500382005420028052100080004821424322194c31173c00620052c00651150880a509504010c8212108005e02206008001206000250818008313001804089228412a008b82800418210a011010434018205106082401008010204508142085024064301800746004284602834518a4812814841b200aa3865008244897098c4411418a4532401410080044cf8083c10109414403112c0e440210020084242051013d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-37791) 9800 1484 35616 256 classes (23,44) 741 737 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39041Form25

namespace FusedCofactor39041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1265388487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39041^2) : False := by
  apply PowerfulCofactorCharts.exclude 39041 1265388487 198 [(-37791,9800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39041Form25.verified
end FusedCofactor39041

namespace FusedCofactor39049Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1265215654 (-37001) 12480 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1265215654 1484 35616 (-37001) 12480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-37001) 12480 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,6,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x1012240a2f80814c14101a08090019100018500c53c9d1a40c44470290a35230181024903940d0504010148052d41d15300010c10400010986a043111422c900805b14088100132c00943080218046084200232a84600a6a428004050314042a0000004086d804719c140880b48443608b5458212804230170870648482404302c100085144942b20010a0969301010cb260170a08a61c448912414a300335026280a82346201c01000208284011090242558048351820b40490177382004083d121111cc240851cda19012b080802c060211823d85050000200a84c1512a120000a28a008004403004c260480998021002202c1105140022181080120cce49c0400b18203a0af01820a00d0240800e0340a0000c1b05000902208100068c282400c40340652001243ce240118101504a000011003654290200088a10a0011c2005ca0000411381350011146e4026a0502017c4a21001922114200c6a0a0b0021d04320ad0021c2491140401880d804848018903488106f038164000686820003b087a82202810441a0050c09410020e500012091008040000460c42660c62010c041aa8950113001410044c000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-37001) 12480 1484 35616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39049Form32

namespace FusedCofactor39049Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1265215654 (-10249) 37680 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 1265215654 1484 35616 (-10249) 37680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-10249) 37680 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1ba155a00420800ca81058806030003b0d2880010610d9381958908401229882258822085960b0a70000102404143001c982a2892210185c80008110931b000641098c848a02008204a450406400024210ca31909300c03302e0220162800101000447880c882006221b8031048c4118c1081f18a040a5105e0a480e0186cc0020b01020800510d0082a94c914b001960a3c8202420839621899804a2505020a04395c400c00800341469080289a110040044a0551a8101924004c132b72a040d8006010894a52b924006521002c9e00207c58240607c2204050282318004055810908280040142890000b088710020404000dc3000851002830821412c290503c04530880fc0360112228030580218011020080530c20412024882440c1084080920421209600080a1c521430e016498010204016015300580010040c2129800a050062015808809c811a0940eba10020714a0800358442144004183200b7480198225b240c00c0d04c480c816004400a40d31050205c125095160000081a80284244b14214544c242344880000804051029000e44008002cc88401840804511910847454088501c0420640000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-10249) 37680 1484 35616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39049Form120

namespace FusedCofactor39049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1265215654) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39049^2) : False := by
  apply PowerfulCofactorCharts.exclude 39049 1265215654 198 [(-37001,12480),(-10249,37680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor39049Form32.verified
  · exact FusedCofactor39049Form120.verified
end FusedCofactor39049

namespace FusedCofactor39073Form47
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1264697508 (-34655) 18048 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1264697508 1482 35568 (-34655) 18048 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-34655) 18048 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,6,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,6,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-34655) 18048 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39073Form47

namespace FusedCofactor39073Form88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1264697508 (-23585) 31152 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1264697508 1482 35568 (-23585) 31152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23585) 31152 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,7,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,6,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23585) 31152 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39073Form88

namespace FusedCofactor39073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1264697508) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39073^2) : False := by
  apply PowerfulCofactorCharts.exclude 39073 1264697508 198 [(-34655,18048),(-23585,31152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor39073Form47.verified
  · exact FusedCofactor39073Form88.verified
end FusedCofactor39073

namespace FusedCofactor39089Form92
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1264352372 (-22161) 32200 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 1264352372 1482 35568 (-22161) 32200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-22161) 32200 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,6,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-22161) 32200 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39089Form92

namespace FusedCofactor39089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1264352372) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39089^2) : False := by
  apply PowerfulCofactorCharts.exclude 39089 1264352372 198 [(-22161,32200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39089Form92.verified
end FusedCofactor39089

namespace FusedCofactor39097Form84
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1264179892 (-24985) 30072 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 1264179892 1482 35568 (-24985) 30072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-24985) 30072 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,7,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x640b8c400022a0281c124a40b0010100022004ac448500821063b40410449000c510001a010b1208222c0c082008544a084400910a02e28c008bb804000ca09001003818c139098412048100802281c62047482c1022006804240650104c00c0432200601918104645410c4045026b03206c0000198640040288404545682240b1054022340043a000a12930c0008841100905c3004960030314041142032000e80a0be002c142020628109512424126050b82400208144a0891002002b928b0290018528200c0054853806480a0148009411000011625bc1811180980050390923108041e6d000504802184838d08000149401630189423144508489a20121302850004616b1800470302997bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-24985) 30072 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39097Form84

namespace FusedCofactor39097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1264179892) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39097^2) : False := by
  apply PowerfulCofactorCharts.exclude 39097 1264179892 198 [(-24985,30072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39097Form84.verified
end FusedCofactor39097

namespace FusedCofactor39113Form112
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1263835109 (-14025) 36512 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 1263835109 1482 35568 (-14025) 36512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-14025) 36512 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,6,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-14025) 36512 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39113Form112

namespace FusedCofactor39113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1263835109) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39113^2) : False := by
  apply PowerfulCofactorCharts.exclude 39113 1263835109 198 [(-14025,36512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39113Form112.verified
end FusedCofactor39113

namespace FusedCofactor39161Form80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1262802168 (-26361) 28960 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 1262802168 1482 35568 (-26361) 28960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26361) 28960 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26361) 28960 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39161Form80

namespace FusedCofactor39161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1262802168) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39161^2) : False := by
  apply PowerfulCofactorCharts.exclude 39161 1262802168 198 [(-26361,28960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39161Form80.verified
end FusedCofactor39161

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table38913 : choices 4864 32 [38921,38953,38977,38993,39041,39049,39073,39089,39097,39113,39161] #[3,0,11,3,5,0,3,7,0,3,0,43,3,11,5,3,0,0,3,5,0,3,0,0,3,0,19,3,7,5,3,0] := by unfold choices; decide +kernel
theorem exclude38913to39169 {b k x y : ℕ} (lo : 38913≤k) (hi : k<39169) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table38913 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor38921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1267988091^3*38921^2).trans z)) limit
  · apply FusedCofactor38953.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38953^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1267293558^3*38953^2).trans z)) limit
  · apply FusedCofactor38977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1266773283^3*38977^2).trans z)) limit
  · apply FusedCofactor38993.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (38993^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1266426729^3*38993^2).trans z)) limit
  · apply FusedCofactor39041.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39041^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1265388488^3*39041^2).trans z)) limit
  · apply FusedCofactor39049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1265215655^3*39049^2).trans z)) limit
  · apply FusedCofactor39073.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39073^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1264697509^3*39073^2).trans z)) limit
  · apply FusedCofactor39089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1264352373^3*39089^2).trans z)) limit
  · apply FusedCofactor39097.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39097^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1264179893^3*39097^2).trans z)) limit
  · apply FusedCofactor39113.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39113^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1263835110^3*39113^2).trans z)) limit
  · apply FusedCofactor39161.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39161^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1262802169^3*39161^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor39209Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1261771335 (-38409) 7880 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 1261771335 1482 35568 (-38409) 7880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38409) 7880 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38409) 7880 1482 35568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39209Form20

namespace FusedCofactor39209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261771335) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39209^2) : False := by
  apply PowerfulCofactorCharts.exclude 39209 1261771335 199 [(-38409,7880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39209Form20.verified
end FusedCofactor39209

namespace FusedCofactor39217Form111
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1261599734 (-14575) 36408 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1261599734 1480 35520 (-14575) 36408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-14575) 36408 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,6,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-14575) 36408 1480 35520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39217Form111

namespace FusedCofactor39217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261599734) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39217^2) : False := by
  apply PowerfulCofactorCharts.exclude 39217 1261599734 199 [(-14575,36408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39217Form111.verified
end FusedCofactor39217

namespace FusedCofactor39233Form127
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1261256707 (-6975) 38608 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 1261256707 1480 35520 (-6975) 38608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6975) 38608 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6975) 38608 1480 35520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39233Form127

namespace FusedCofactor39233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261256707) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39233^2) : False := by
  apply PowerfulCofactorCharts.exclude 39233 1261256707 199 [(-6975,38608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39233Form127.verified
end FusedCofactor39233

namespace FusedCofactor39241Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1261085281 (-19241) 34200 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 1261085281 1480 35520 (-19241) 34200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19241) 34200 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,7,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x209035000b10840ea4180c35040106c28c002810101020010a80c1e41000c182420050a8200258328044c21a00100a0f8018114001dd05052018844824040c300640a802a5209c0a84063608e00a88200459e110000521000524240b04021839446ca65080021044202c6081202020a14408280c4440412002041032a31489410a0416a20121e40a4002408002020b10840619104480125d004100010280b11093104409089b2406110800020c812e1a542848882841201234418040020e6000060212138044884440082800302cc8501c40086010928a86080118b28010704c145010912088a684024091b1ec00b0481043102428011d2841884000012108770510c43201648001020200540c00d1c8d2091a0800e208a6004310ccc002a4cb4b04c4a008014080120a10402c1285064062848740231081b5150822001b4049d811402016206400a10000a82c801020a0084b0ce1480792420000903180151500404810c8852214000b80c05003204c300464030aa002c00810b601001a2ac0200034046014d81c5238620306001420050210667c0c901a4810a811800311c0212c80400002443c42721225d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x1818404495a0a660836483b8df095a892808a17221e241247012318760800c94db00242054990212c1f54cce2e929cb0218c7687656c4b12137dbc688d21592a2b211021426e99cb0221e146ee9a1c82fbd2a1147805284b400093989a3802a200291f0d034c03464301480305150ac5a1d001608419145d802298c86925146d41dfdba0a39a8ec44a181a85c5882405321ac0250620461c50037647a91961b8d00126dc01c3c62010254067d938fe1c2172a9bc83d1e4a2980d3834180a484fae780515b4063c01147321510a22a21f7413cb4628b2dca0bf45c2540e5d7a24c311331b62a36c664461922f5d381521d17e829da68a3169e4177c23a2284542671440163016d4500f3af949280c160e580ca093c5e09ecaa7421c3f8e4df30152048231e1c01db240018ec34c4af13760251c3102305201ac26501208d1d0ac042911b8ace282edfdc15b14524b098ea200dd144c10834005c2d1a854506009406131601960587c4a0022a00e2c8ce48001690a500e1442a5efa09c2cbbb143c22069ccbb614204426a2a4d40588b1edf6424691b5370b718c2069ca4ba399957c1a4244c950212006d9498008370c62407124123c22742880a40ad487d8ee09360c33282d491010c0c8ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0xd208029c4600a0e4050452008cd8800a280910c34410000ca4c020710144b2a00a0401215102428d0a2a20000036392160c92300a1818002688824080c41854064210800b08344b0468144e04a0cc430102850a00014c0045f0b8000185000886210a9282100c00c1110286d009a3a209000882c5e30023200a62c0d0121607988400c04702444a410049852070c21442e08001a422409240490a51100333800a207084828240c201404521060f449604a045120012162ecb891a300864100055056122454006204a6192122a910a006046220101208d61505e81520840cc008204047a0b00039802004c292c10003061260c08044044ad02261406085c4218b1004002012c94068001208c802b00186610b092561800802482000f90042f075002d10043a70248440028a581200063c042880b48d4d025182c402005102602c845c0c50400380357088028b40182368a009c002120602020902454003244348c208881300d0a000386a20c84444400000014b9802aa202420a0021232903a100103614884430007c1002064211600a16181360048b460028865c09210496002001352018160a040232400a870004320628a0008580ce08014041a0025200a99ce04402c2800a200820e84e7e8808030a31016823099122c1880218000a3013808824008b00810158886882163119404bb46800404439c2940101042006401808530c6044a8228880411090a392808489a800ba314c00030ec00884004b1602f055420000068069800000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19241) 34200 1480 35520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39241Form100

namespace FusedCofactor39241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261085281) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39241^2) : False := by
  apply PowerfulCofactorCharts.exclude 39241 1261085281 199 [(-19241,34200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39241Form100.verified
end FusedCofactor39241

namespace FusedCofactor39313Form63
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1259545063 (-31375) 23688 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 1259545063 1480 35520 (-31375) 23688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31375) 23688 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31375) 23688 1480 35520 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39313Form63

namespace FusedCofactor39313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1259545063) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39313^2) : False := by
  apply PowerfulCofactorCharts.exclude 39313 1259545063 199 [(-31375,23688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39313Form63.verified
end FusedCofactor39313

namespace FusedCofactor39409Form72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1257498738 (-29041) 26640 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 1257498738 1478 35472 (-29041) 26640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29041) 26640 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,6,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29041) 26640 1478 35472 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39409Form72

namespace FusedCofactor39409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1257498738) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39409^2) : False := by
  apply PowerfulCofactorCharts.exclude 39409 1257498738 199 [(-29041,26640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39409Form72.verified
end FusedCofactor39409

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table39169 : choices 4896 32 [39209,39217,39233,39241,39313,39409] #[13,3,5,7,3,0,0,3,0,0,3,37,5,3,11,101,3,5,0,3,67,139,3,23,7,3,13,5,3,31,0,3] := by unfold choices; decide +kernel
theorem exclude39169to39425 {b k x y : ℕ} (lo : 39169≤k) (hi : k<39425) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table39169 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor39209.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39209^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1261771336^3*39209^2).trans z)) limit
  · apply FusedCofactor39217.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39217^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1261599735^3*39217^2).trans z)) limit
  · apply FusedCofactor39233.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39233^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1261256708^3*39233^2).trans z)) limit
  · apply FusedCofactor39241.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39241^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1261085282^3*39241^2).trans z)) limit
  · apply FusedCofactor39313.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39313^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1259545064^3*39313^2).trans z)) limit
  · apply FusedCofactor39409.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39409^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1257498739^3*39409^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor39521Form136
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1255121833 (-2529) 39440 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 1255121833 1478 35472 (-2529) 39440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2529) 39440 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,6,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,6,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2529) 39440 1478 35472 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39521Form136

namespace FusedCofactor39521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1255121833) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39521^2) : False := by
  apply PowerfulCofactorCharts.exclude 39521 1255121833 199 [(-2529,39440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39521Form136.verified
end FusedCofactor39521

namespace FusedCofactor39569Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1254106593 (-31119) 24440 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1254106593 1476 35424 (-31119) 24440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31119) 24440 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x1286a2aa41010200458b102b16800440510c70406a20c8483c01090e0808122192603a08104c128c0045304a04d012005203b48a024848d4009414401720a6843021204e40002449c831300a050a04c0e8f60292040a8010803405142d202e0022284a314810152f828050ac008403360988c21401003650c090281228105626400110aa2604ca22029134000d40028810c5684040426c34308850808601808380cf0818d8c0713001022818053886061104881c2110d9400d0604689c4040840425040271494202269629701200011200844007dcc180804d02cc06246264102440c260270d242080092038110b98001962881b001c0f40c000608061044088d156acd04802040838419a8046820149802d141039202290280082b0d6120841a26006100513606408417902009a2010c40c808e30562412249040026628584112228680408269a8011c3201005608408b0a26089604692216100d1910916840420061058048e9000e2f000a800140a39000954a843084340042c6a710d080101c098b1002103a54200c30ca00a80101448f3038880c200584096821284c406450244308818e0d0003414685d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31119) 24440 1476 35424 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39569Form65

namespace FusedCofactor39569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1254106593) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39569^2) : False := by
  apply PowerfulCofactorCharts.exclude 39569 1254106593 199 [(-31119,24440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39569Form65.verified
end FusedCofactor39569

namespace FusedCofactor39593Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1253599743 (-38025) 11032 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 1253599743 1476 35424 (-38025) 11032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38025) 11032 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,6,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,6,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,6,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x41082050a005002000a862c028bec4040031c0030400003068401000818414500400110208a0a40865b2298228088620210080094e0a22228a604846c0097000000012a1485e07940010c0f912215006c2100020089000cc9058c280d6b40182990a0109141d8a0440421042041080008a0c0001b20084001802401c400230a0a46a8946800800822104204ca090000210148202c20408020420084824228804040010ce026481c8ca028705624c014388000702a000120c0010080008114a3014086ca40000000903408804090001806012001812001438b2c001064f0980a2e4032524c16a185049314a4000a440162d9a2380c66ac4402053948282c0000021800010001901908888438b0554223409dc41c24001d3017510041320ee410090090545c08cbd5104000014501018201e91580a8a80c2404e08d4990cc801b606a409130040508404200c42c0404010d000105804a0984c28e600005a240220020890080130310010185e33282c0a0100b004d001402000d4040c587344051501420028100010018c43903638c142daacc4880002c96b243304168201100062040108901f61a702b0088005d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38025) 11032 1476 35424 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39593Form28

namespace FusedCofactor39593Form133
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1253599743 (-4215) 39368 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 1253599743 1476 35424 (-4215) 39368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4215) 39368 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,7,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,6,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4215) 39368 1476 35424 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39593Form133

namespace FusedCofactor39593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1253599743) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39593^2) : False := by
  apply PowerfulCofactorCharts.exclude 39593 1253599743 199 [(-38025,11032),(-4215,39368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor39593Form28.verified
  · exact FusedCofactor39593Form133.verified
end FusedCofactor39593

namespace FusedCofactor39673Form53
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1251913933 (-34055) 20352 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1251913933 1476 35424 (-34055) 20352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-34055) 20352 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-34055) 20352 1476 35424 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39673Form53

namespace FusedCofactor39673Form107
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1251913933 (-16775) 35952 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1251913933 1476 35424 (-16775) 35952 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16775) 35952 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,6,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,6,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16775) 35952 1476 35424 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39673Form107

namespace FusedCofactor39673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1251913933) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39673^2) : False := by
  apply PowerfulCofactorCharts.exclude 39673 1251913933 200 [(-34055,20352),(-16775,35952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor39673Form53.verified
  · exact FusedCofactor39673Form107.verified
end FusedCofactor39673

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table39425 : choices 4928 32 [39521,39569,39593,39673] #[5,47,3,103,11,3,7,13,3,127,5,3,0,7,3,5,37,3,0,19,3,0,199,3,173,5,3,7,31,3,5,0] := by unfold choices; decide +kernel
theorem exclude39425to39681 {b k x y : ℕ} (lo : 39425≤k) (hi : k<39681) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table39425 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl
  · apply FusedCofactor39521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1255121834^3*39521^2).trans z)) limit
  · apply FusedCofactor39569.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39569^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1254106594^3*39569^2).trans z)) limit
  · apply FusedCofactor39593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1253599744^3*39593^2).trans z)) limit
  · apply FusedCofactor39673.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39673^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1251913934^3*39673^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor39761Form119
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1250066073 (-11439) 38080 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 1250066073 1474 35376 (-11439) 38080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11439) 38080 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,7,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,6,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,6,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x90289a08425c82010c61580408200102b15490188220828632816880840528d80c805060bc0008a190224003c8410802c20854dc200880214808000ca18a010aa0b0204438242211010000017418111d0084a8410828087c1920a200221248028829023045020091044113a3002c20089040ec14928246822136344000b346010900800256e0034040030586408c0ba10010700b34028005453120454a50c1700020900005091416487513c000808400100404206781a683808048c093080b098218624028ac00113d045282070038810102909ac20690840446004444009046206046803101158020d040000c24c20490d000c006802c5020483aa1084449804800a02008c031a695173a0202000a002462091000822416005603018084200a40128c80050286c8508cc942000108186042068082004840082601d1400200462a0a8848226018018069d431245047014220100440608080035e8084300807263a0800f1426411082a041022c00110b4641c05084ca2400200a19601a4100191901c4e0012080028980914084a011085094030000e0284d018205000c4586a64803048009010902008729022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11439) 38080 1474 35376 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39761Form119

namespace FusedCofactor39761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1250066073) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39761^2) : False := by
  apply PowerfulCofactorCharts.exclude 39761 1250066073 200 [(-11439,38080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39761Form119.verified
end FusedCofactor39761

namespace FusedCofactor39769Form112
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1249898424 (-14681) 36960 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1249898424 1474 35376 (-14681) 36960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-14681) 36960 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,8,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-14681) 36960 1474 35376 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39769Form112

namespace FusedCofactor39769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1249898424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39769^2) : False := by
  apply PowerfulCofactorCharts.exclude 39769 1249898424 200 [(-14681,36960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39769Form112.verified
end FusedCofactor39769

namespace FusedCofactor39841Form96
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1248392106 (-21409) 33600 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 1248392106 1474 35376 (-21409) 33600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21409) 33600 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,8,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,7,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,6,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,6,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,6,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21409) 33600 1474 35376 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39841Form96

namespace FusedCofactor39841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1248392106) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39841^2) : False := by
  apply PowerfulCofactorCharts.exclude 39841 1248392106 200 [(-21409,33600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39841Form96.verified
end FusedCofactor39841

namespace FusedCofactor39857Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1248057985 (-39345) 6368 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 1248057985 1472 35328 (-39345) 6368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-39345) 6368 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,7,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,6,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,6,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-39345) 6368 1472 35328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39857Form16

namespace FusedCofactor39857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1248057985) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39857^2) : False := by
  apply PowerfulCofactorCharts.exclude 39857 1248057985 200 [(-39345,6368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39857Form16.verified
end FusedCofactor39857

namespace FusedCofactor39889Form55
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1247390412 (-33839) 21120 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 1247390412 1472 35328 (-33839) 21120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-33839) 21120 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,8,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,7,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,6,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,6,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,6,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-33839) 21120 1472 35328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39889Form55

namespace FusedCofactor39889Form80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1247390412 (-27089) 29280 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 1247390412 1472 35328 (-27089) 29280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27089) 29280 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,8,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,7,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,6,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,6,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,6,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27089) 29280 1472 35328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39889Form80

namespace FusedCofactor39889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1247390412) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39889^2) : False := by
  apply PowerfulCofactorCharts.exclude 39889 1247390412 200 [(-33839,21120),(-27089,29280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor39889Form55.verified
  · exact FusedCofactor39889Form80.verified
end FusedCofactor39889

namespace FusedCofactor39929Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 1246557201 (-19929) 34600 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 1246557201 1472 35328 (-19929) 34600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19929) 34600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,9,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,8,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,7,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,6,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,6,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,6,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19929) 34600 1472 35328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor39929Form100

namespace FusedCofactor39929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1246557201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39929^2) : False := by
  apply PowerfulCofactorCharts.exclude 39929 1246557201 200 [(-19929,34600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor39929Form100.verified
end FusedCofactor39929

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table39681 : choices 4960 32 [39761,39769,39841,39857,39889,39929] #[3,13,7,3,151,11,3,79,5,3,0,0,3,5,13,3,7,29,3,61,0,3,0,5,3,19,0,3,5,167,3,0] := by unfold choices; decide +kernel
theorem exclude39681to39937 {b k x y : ℕ} (lo : 39681≤k) (hi : k<39937) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table39681 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor39761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1250066074^3*39761^2).trans z)) limit
  · apply FusedCofactor39769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1249898425^3*39769^2).trans z)) limit
  · apply FusedCofactor39841.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39841^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1248392107^3*39841^2).trans z)) limit
  · apply FusedCofactor39857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1248057986^3*39857^2).trans z)) limit
  · apply FusedCofactor39889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1247390413^3*39889^2).trans z)) limit
  · apply FusedCofactor39929.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (39929^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤1246557202^3*39929^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt38401:k<38657
  · exact exclude38401to38657 (by omega) (by omega) pr co eq lim
  by_cases lt38657:k<38913
  · exact exclude38657to38913 (by omega) (by omega) pr co eq lim
  by_cases lt38913:k<39169
  · exact exclude38913to39169 (by omega) (by omega) pr co eq lim
  by_cases lt39169:k<39425
  · exact exclude39169to39425 (by omega) (by omega) pr co eq lim
  by_cases lt39425:k<39681
  · exact exclude39425to39681 (by omega) (by omega) pr co eq lim
  exact exclude39681to39937 (by omega) (by omega) pr co eq lim
