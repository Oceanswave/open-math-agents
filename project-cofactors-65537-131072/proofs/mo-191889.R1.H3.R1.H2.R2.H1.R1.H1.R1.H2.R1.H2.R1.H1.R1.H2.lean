import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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


namespace FusedCofactor83233Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 763907549 (-82655) 9792 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 763907549 1152 27648 (-82655) 9792 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-82655) 9792 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-82655) 9792 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83233Form17

namespace FusedCofactor83233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 763907549) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83233^2) : False := by
  apply PowerfulCofactorCharts.exclude 83233 763907549 289 [(-82655,9792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83233Form17.verified
end FusedCofactor83233

namespace FusedCofactor83257Form51
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 763760737 (-78055) 28968 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 763760737 1152 27648 (-78055) 28968 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-78055) 28968 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-78055) 28968 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83257Form51

namespace FusedCofactor83257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 763760737) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83257^2) : False := by
  apply PowerfulCofactorCharts.exclude 83257 763760737 289 [(-78055,28968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83257Form51.verified
end FusedCofactor83257

namespace FusedCofactor83273Form107
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 763662902 (-60375) 57352 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 763662902 1152 27648 (-60375) 57352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-60375) 57352 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-60375) 57352 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83273Form107

namespace FusedCofactor83273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 763662902) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83273^2) : False := by
  apply PowerfulCofactorCharts.exclude 83273 763662902 289 [(-60375,57352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83273Form107.verified
end FusedCofactor83273

namespace FusedCofactor83393Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762930134 (-81345) 18368 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 762930134 1152 27648 (-81345) 18368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81345) 18368 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81345) 18368 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83393Form32

namespace FusedCofactor83393Form97
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762930134 (-64575) 52768 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 762930134 1152 27648 (-64575) 52768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-64575) 52768 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x128444880a84b1d822088982018380a20a1118382444200c0209203e1500414003a071320334130058890a4b80d00d04314002059147308004b2306480a0a8189100111ac150a00256c4711380432680104000e492100e5584121ca804290c78250204405a2c89012400446d070401ae227004028208a0401615b0c00048894090e29111a12005c3014094830c4e042201204409730800261006a66a824410c0040242031248c0e903024855a835030425100029028e62400d26185004082315840c854470000a11500004c819612002a10638a0302000182381171e29082c809b2400750a0c212b9821882469520c9021005e2200060123dca8e325e8000201820524060192814410005418b0978121410ce264016000f9b221c450109803c080ad06030a29200642084b050899d68202a0f10800949789301051081b2069008dd10402914000334280742900129100864980209c12091c1e21004027a8824a0280828312a1008a9006c41515424302a600abc000860905b00209886281863024c00e844a02220c0700e007254ac04a0404805b59315020a210614d23892108cc10080a42552951010007800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-64575) 52768 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83393Form97

namespace FusedCofactor83393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762930134) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83393^2) : False := by
  apply PowerfulCofactorCharts.exclude 83393 762930134 289 [(-81345,18368),(-64575,52768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor83393Form32.verified
  · exact FusedCofactor83393Form97.verified
end FusedCofactor83393

namespace FusedCofactor83401Form85
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762881346 (-68951) 46920 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 762881346 1152 27648 (-68951) 46920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-68951) 46920 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-68951) 46920 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83401Form85

namespace FusedCofactor83401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762881346) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83401^2) : False := by
  apply PowerfulCofactorCharts.exclude 83401 762881346 289 [(-68951,46920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83401Form85.verified
end FusedCofactor83401

namespace FusedCofactor83417Form176
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762783792 (-21465) 80608 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 762783792 1152 27648 (-21465) 80608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21465) 80608 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21465) 80608 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83417Form176

namespace FusedCofactor83417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762783792) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83417^2) : False := by
  apply PowerfulCofactorCharts.exclude 83417 762783792 289 [(-21465,80608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83417Form176.verified
end FusedCofactor83417

namespace FusedCofactor83449Form168
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762588777 (-27001) 78960 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 762588777 1152 27648 (-27001) 78960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27001) 78960 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27001) 78960 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83449Form168

namespace FusedCofactor83449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762588777) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83449^2) : False := by
  apply PowerfulCofactorCharts.exclude 83449 762588777 289 [(-27001,78960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83449Form168.verified
end FusedCofactor83449

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table83201 : choices 10400 32 [83233,83257,83273,83393,83401,83417,83449] #[19,7,3,5,0,3,59,0,3,0,11,3,31,5,3,7,23,3,5,19,3,11,7,3,0,0,3,0,5,3,181,0] := by unfold choices; decide +kernel
theorem exclude83201to83457 {b k x y : ℕ} (lo : 83201≤k) (hi : k<83457) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table83201 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor83233.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83233^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤763907550^3*83233^2).trans z)) limit
  · apply FusedCofactor83257.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83257^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤763760738^3*83257^2).trans z)) limit
  · apply FusedCofactor83273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤763662903^3*83273^2).trans z)) limit
  · apply FusedCofactor83393.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83393^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762930135^3*83393^2).trans z)) limit
  · apply FusedCofactor83401.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83401^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762881347^3*83401^2).trans z)) limit
  · apply FusedCofactor83417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762783793^3*83417^2).trans z)) limit
  · apply FusedCofactor83449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762588778^3*83449^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor83497Form124
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762296489 (-52745) 64728 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 762296489 1152 27648 (-52745) 64728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-52745) 64728 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x4808481004394808b0d4c900609000142680c10280062210a128060001c0144c048a0425032320389c00241010050cb00d20800c8380a1099448010208116000885a1001e284c8221054042180403931d000880c1010006bd892282380a1100844c0300300d3a8001002315054424009080104c03a28840c30210340410d90a1199284000052009464002814c00ac060301084123104880041120a2e74040400140005010046018d34a75421088930090060034016281024001849840921a0018808ac01068200801208c40c08d00348420223002220710202052135840089e8229410380130430c48051581c0402460498405a0080840cf034d03a89e0004042000120000a12282c91022a52860b80010166805000a8a623204605d0800838adc0068080060b059a30084804001048d04426c6880010044820760a4941220882274600581441481182281003241440044249004254208414043e000002e830223a010221c121108808019431402154166e10044010a40407908210058410a9e000450c81120000a51b01900a0c1041431940b44042020562a92031045008630ac020410012051341084b9022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-52745) 64728 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83497Form124

namespace FusedCofactor83497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762296489) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83497^2) : False := by
  apply PowerfulCofactorCharts.exclude 83497 762296489 289 [(-52745,64728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83497Form124.verified
end FusedCofactor83497

namespace FusedCofactor83521Form161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762150450 (-31679) 77280 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 762150450 1152 27648 (-31679) 77280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31679) 77280 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31679) 77280 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83521Form161

namespace FusedCofactor83521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762150450) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83521^2) : False := by
  apply PowerfulCofactorCharts.exclude 83521 762150450 290 [(-31679,77280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83521Form161.verified
end FusedCofactor83521

namespace FusedCofactor83537Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 762053130 (-83505) 2312 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 762053130 1152 27648 (-83505) 2312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-83505) 2312 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x1180c8285a2c7254158fc90b071c66119117240a275431163b05600b0b1245130b015f014261c4079417323692d66633673c8194548398862c17f0005f53538510143505d016b4b34e8d5a0126360b2f966480e1038fc00d22951215b5bd0043512040a8baf0222a60188a51030ab5b220d9020407c1b0ce414700688d9a7f00cd1c16289607bb15172068cd38c2dc20421db006204492b2c8de15a58d50984a420e1a6c64184a2561b83ca9c1520c399681202396dfe1051524f230b584100630a28b1d33f91710f04110fb840505ca06ca916c98d4a02322ad7c455d81178e86994446ab6ab1114cb0b8f440dd511f5aa26202958c9b44a9b029d05010ef84410784744fe65c68a286300410d6862792545043fdb4e20240b4ce182541ca9e0ec352290c131b2c3821290c8558d2d43d89a6a491023006dc21021da18e598b0274546ef0348a341c59807f2cd88b0071413986c1f010204d8226d6a86045288c032a2207ae8a81024561005ed6d42454a25801f8e043809334fa683632402d58b96696b405d056140450e5657d0007f41a308ce09514c09e73663335a4b6267414f011c321407d4068645124686803506e3446157228127444c4331c706849f8d415271a2d0a0980c4000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x2481a394c45884c00580820583050080022440200002c40c06cc09241aad04c080462844020106240401872494068700625000821c550280002020005e110004848900406646a1280e302c0a018104a4d56198154810a0148404800001000b2050441026008208084a40a021225d4830be2200840124068c40c2e043892158459600008d087d180016202a9a20f3308c001004000982a1b4d0042009457822209500012548005000db78823407202010ccd0e242d80050a04018c076011414b6807b0086d53021009960400c05596f14021122228892c1c82c1100220001118622480088c04380808182084810aa231631c5000001ec01100c0248088900a080140403488a00028420c01014286ad10808a08d8920880110082a051042aa5185329085110002f040880a1b64519c2090bc06500a9840820200070408600d7544034084111d18400523c42604841d681824080408c006088002600c00c0c60a000a494420020300221258180500000094910000448300061190c9104280028820806410a1a00f2222c604240808960826000102cc50385ad00098000e40052960014000012180d71082000048400700082142c009111815004004880065195aa120c900055022190e10417a05830058b150181889a800420012180e4070394000052040210216450090438600369c010af244c200310f8a0002c002129840405213010d14fa2440051000c00422053800a0981291886232641107c24580a6124281009091000646006359c281ba27ebc652),
      (71,37,5,3,0x1164729716b1d977f,0x4704081081d040020810bd80180040030060050849100042920a80010845514280014a0e024002066900004a000019026092412320485101a2580501103b88022100401099330102880c430002820e025e20841000000c22108068820852217e209020820801c3028614038601420594200555704019810081c406b3824c00002c0741828040408024a4838280100838882b094431009d0004426002503a0505160400408020a430441154040068120300944204461d010024a3c8c20214caea0600609102e0341008173a09a8068042240a40880020a42005080812a030a5c8160001188c889b0a000ea002920002452010a809414a2382a01c24040028210740a8041ad800a0022004410500286e4420b445182012a042200410c40461259206aa04284420c80d42c0c00465a8c980b00420e519221102088012b2041c80002200193830940840310116003208029008200d200078d10c31451a21019310029000208692147480800c1e059010840012183603f9200610980a002390026a72040a04011a506100084c436208002481012004de82a7102181c4021725086407414c40221c4020300405303c19011002004008240064108622001380006704c09300aa06b04491f06029342020aa8c04c25090420b504502648200005446084240682400300cd25b990488230246e00262410a3058102440014002215204900a980020811424101a0730a39462001003465140080050890f1c0b2850027a09081300228c481c9064042938882042cd034204000904c428188040314d81624434140a3236010c13610c084066a41a4a214008b804285040085b18a6605c33402c8a24818042506b4880e5820210800000000000000000),
      (73,35,5,3,0x1eb22c742790b8d135f,0x1a2a2202002e0e40f14532b112b09002b80881b3810820893c49c1024c1411362e04131600ea0d0a18c43c64d900071c3f80860b8018010e043734c0b1cd098832e14084482c0cb45010131980df0040701261d13a81e4839a0d0141c641821c2a48cc9628a0562f40155f0001093005ad2b9471c2400c03780ac29c561e4340036a708d84ac5012689433d006c22980c8410c448193563d8482846c00049405ad000965f526b1d06530880001a2056e0e3513880558c112bcc480844c1b84b42760d242878218a56214185398138a034b0009988aec5011544802013014564c0c8d85840c94a80ac531c41117810005a749b0052213a2809cf50aa1916891042468986316807152e88236d198540921e7020ca20c12b6954e490924621e15468200d148011b42dc88545312a0c16aca4182052614c4f132d0011501465241b362880000430ce08aedba8839861000008a366c1253140544005a6479194325020c129ab4182a46515089da16c4009458020b1543c231248493954b6a41822982073c248150cc5b6208ba54700b4630c8b1210448b44c2a8579c80a2e4225006c972d00040f44411c651a80a949810d0d898193514064020091544051ba88cc800696028e40ce50c1423528c20f0a12583721690ec191080919ea4418d5008e456383b5022c00008865305c6b257d348005ad01490001b10a090de3564c09118410980ca21b005e6148b24051a90d8872b6001613c351ca1a80f60180121c714ea5ad0064840007d54017a35028a3499892a1c20c131c140582ce093c0ae45c3240701007d80cc64040516981a09108143a608c859c68196761038400c00e83080fe1c70004d931e118c28582b803464103a364414192041c91e48820840e6c0880ea00486a446a6514781383a0020222a2c000000000000000000),
      (79,28,4,3,0x130b409e755186fd2f37,0x480068680fa600908902b24a000034c0346080540215709002060a10311c6d0412cc0a0020000d8400e100e9085321824112000e01331580438080c040704231024120a80b721451021001045078a1081409e1532218080050300882d601a0025c418062701006114129a310018ca0000856a0012505340806401454b00c0268900218009700322405238684802129102c14001b1504811819810aa423012800216a07200c204a07824201b00061540119800904182111e4460ac100a700004248ac5914a002219011344468424441009c049720a3028094010408680a80201238ce248b625044008208804893822406e0044020003d719822c0003c10020b3030157000300b2c1820025100028603480008c317a80c800a0a9302268840409442384088040104e3810204881e01310c31a2a11180326209034281401c420114400040554d278640002806011c660018e9ac0800606040081a154a04988c0001c5a0a004a40894102248301810c0aa49081a01622c018104a460140c50d203008120663d08a08088320410104811304207c40204540c0e21490209090d10900414104e388c8509001202c1522010619d0400c5401006d008c4259114021000c216e0286e4208188460600322011426056047142431001830208220240c138012415aa09148040610001456a88a902638416b420800044a2941c004065022828007c04043624107c0412400e2833915a00200050208810a30424d102061525021000000246816808fb2ee204402309200888044c28052420a2064084448c4020910822862cc1010204118100485483a02e00036a8200264a4231040018284803842c0a3562844150050428810162344218103c80225049c0456071200342499800280015018040889893892083412044101048b409ccf401490a80a0a044000a8120965a00a014008a4405e414c50006000a214e00001a0150a70c80461111044a818e340625000410000b0a8642912186a124c3002c041b001802c00c034a04801070c829000ce4612690040a1448084c20129a08608132048906c9214028110205080000000000000000000),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x450401542608c4400424001082b600678082a50410870045024050102131060010c090f480061824880215313670c0000110c24240020830346249182095104027c12400550100406a0e4ce0a81000610000e800206069402420c40053b0a60205002b04120d00002c280e0610088018a0428005a48231102c0080224c06605407a0182434004002441119340020a512d4402cc01561099003019040000a00a0021cca8194480c8628147034400008088cc4048482202c08463055018e20280808230685248029808a309892013884001804460000018069a72a5c008fa06000808234051514080400c040821526430c5002488402402da0a43140002a0064005a8cc000805c80114400990e01241908300080040784064ca898800414a40c00812202860a000340ae010700129c022080dc50480802001921000a8435b08004020989000009190c522316800002c6c088a20011034a2510513c2820840a100b020c8418e28801121c0142204004880841a0a04633160a0832200c0091031102211e0938250000010d002250026d5c048000951049504621a1841100040048882a08f09a1000a500000098281cc60442091415040340c4ac20050c6080a422088b43104089210082060826408a407c0d008113a826401a1800005c50a062402c1a061080129c1401860800004846189301a081d011800440500616282482020a844dc012029220820264a000cc8282a00803b0a084401100d9ac08030071b10028141460a09203c0254056002444330413638d2123089018400000a02080218a52a038e0c04750001338025850a0142988141c8921010ea0002309484004904512880024304004c0a781b80110a049025008d4a0044094c00000480946507340a2b01040000132804820524429c04000264c286400614340a83304500252804802080c0c1266002410200359618a84440054341a540044084405128580009b80030a104300157040223201020c5000141042502d03803360814804a06082081a40291023d04e3000086038160952d161214111004002846291015928200222a411d4830c00b40b000000183202400839600355280a106029301800215026000480e008b20612406021700200734cc8048100aa01244a22480f0148b100085248131100021203909000391a0b90126006830105978c57f4ec8d015ce164),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x42308c49104141051c284e048901c01894ac1260482e2a082c0102324c1202000508263810c20a540820523a504049280920a00f140bc62319281083140200400109c044750680160e1128000002188905215200489603a218440a607d40004019a706146204002e90c91022b84b021d00091a501112e196120081425041180040108160ec0a0001880088e6112a0580002e0485c660051000004504038880a84100808340131100583030ca0443a24641a0480ac0c35c4cc401822600040c0011a5a20fd44e0088118040487308830000cc00a58180060222a11d32c01604c1109892a0ca0056894400d4c22a00b0ca51864000654040002440e438a00818080844018460048a407a2801140a0e35cd0020ca2041203b0a008082721008a01010211833818800062001500600099580041004540d0d8004b000368031180c0800212400215030128811108680c21c020045142000a0146908480806f203480b4814b300100128a008f110d8c080002c38081114a016034e5404028040588854140252900402042abc88082a40512471150c004800422024401c5600605280040004382d41403013495194074224e0031013265080f882822d00018b00000523027a8001832060802c360040489a7030c9190060012904200002212a0193a8364c94a10b190000114a0294400004c68429499360ae4c02a42200002104a4003004c4986072c890100361a00830260c000af206250000068c0005a20a08f8085326404600392217014c549640601415a0e10001000a50300351c011202210009001854471245012a08089eaa10201004a5201415088d0100a01015396034029444080e1a0000818d844788028a40040066940968096027b00809084b14028002145100201c2180b0844408a40605420012420008180c4600b600069000d8581510041000d4c80030054002300008c0e60c42040402880427208080286e02410229820059d6382814400a2f0128900310c01108080c08028e13811200010153000130c52986802a2195801148b5002982a48c8441903401a65c42a2203000c0d280198000608867090100c408803915f822d2c4001810003220c011991d6181a80902c13122e1102986060d00446401608080410a8088e01051000004500331d0903a0000d02a4433888008c000281b83408401000c41052140802434c3a444052c48005c20690ea2044984ba001023143072cc0100015f0328110c22e0348900254250488c2000000a44383400b0571101c8400100201460840a4c6231e814780282480a4901052e250208152821840e320850002024192620401a082a3a0903241a948c01c04890390a1c504141044918862100000000000000000000000),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x1081060818ba011620a10045140908a420522108050195980b400e3241500004a1023940144803040189104a188a4e10138404e102d4a386a4020092a2144082215814306a0cc4000882442f0e10024016da2d48a000c3200a16026082a509040c20f0c2020024a4c1090884541f00e220c1502400134c633034011806300060c0131a21818c2c40e22102929084450006420244096b0e2861c13040a854801048e29b7423d88602201016820e0410052e4c0b1c300aa00340363088031804d00290646a60800088c44412b83b584083d40942180212008098c11a10b00b1b88a5043210e20251d4000158389281e02c6c003906828060954188a498222d844280040d280a70340a000a52900920a82a8880518d7136482219424081d098100400b18422004210981331c02609284090a01ac0482904d11623509980804259880e5018858410a005202a8e0241a1503125145c404bc040a7128325233400142226f1829003780ac02c00026643a344030a480410020a185050280a1440829c5014230900a640048210b1204c8004c80b90c0d19058232a002a298b01c0049846816200301140c54814210835444201064a1285080a2d79600001044a25015e72409804813c200916a53501219860244981504408b0a035cc30a7444aa0002284e78015012e004d0a984880dc24c4e000c98e025320930a00702126ce408110542204850d12c812028404e811288002600144132089320386c20498a0346d8080ce080400890e1289b90839b18301434108072483006830000ac0da100d0440904003280f448124091780a600104811058042d81a800060b00609270084161c060c6ce084ec8a43848801008398080db16028c9021b0e00648826411400320008a440b9010a02409a4585090221504488139b2420700286482652038c9800391921d80890ca859003a405400f390a20002a911728619d6028688110540c912030cc2405652b448021e40900c81273d405229104000034f5a080850a42930402111560842140951814406002340b10c9009c068ca2a002a620d04c58180e8099000990246842090013280486214051ca08114280a05050c282004100928601162e1b320001a01a80f6004a0c7b222140016625260a4728101e9011d1452460542c12038aa0240028410d08c053808cd210088cc85623445904a0901ac0280810a483201c6640c8421002210c68010040c85c081214c2309364758c50088aa0a824804252800281607280a581000a150da220c9288c1548300a0b04e001b1a03c0a48e0d400015c520238426105288ec68068424418c808024200c214815e0850d6e0ea41111888000832b1104a005900c60088636016003a8061c68193a5004103820b4040220308de2176ca3890400950a810641c30a386b481120013000511084a4a04223811a18c0c22c6401830006300c401e06631964001205418223807815108848419292002021878218104852a08320342802618102895a2db4012004387a1120080011982b06140d4220811462a4802012b0e295a0439010c40439288c290448c010600914014e204290000541263801680cd4c05008422502128848145100428234402e8c08304087eb628b476067981b8b451b5e),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x87644386020124b41004846a520f60105a302084080200005168204b0102256042a41000400018894210ad4516500e2034200449888a0421442d04ee08160012e0000d8802004eb86a24722103a0d00081c48100110220a904a4014080984c440dc002020146210808244da406d820030e02485000224008008c233457000100628a2840e05000446c0518970440409000410b010c10c00c0016003290443e728846094c151e40a200028352008978812881105e249104070a200008023018201095403a5a08c0a485198026032016290000a082b9ca3103488450214a0a0440101804b2c2138400e02365022308023822380c012510d0064a304190c02483f50801a0010426419b0814510232100a63604423c320210808a0c6281035c06a4910610220202c80f8475903231120005208890404134504f3014a98440080414408148d300881a420a2a00d4844c130000d020c0000d201040020106c404020a8f58481041a310040c0b000d1400a220042301441a85ce32123001690941002c1904c46100c1a8a94811004184070040801b8110a0a417aa18222020209108f1024007304509048b4158010000002810a072120001029a822891811250418044008738114b3284021608083d0e40e0251c4412808000314718005120946200a5040400111c0b040410a5204a0012200620e004b028736000110408050c21804c40900098d8002320000a464800806213453000d80040718406e20c72a49400b1902080a343a080000864200201001135006363c700a08534405030018464001481250090b360824441006a2151909860070064010e204144e0181360004017070864c0846ec40310402040121044020464102c35000549495000561a04131020110424010201046011bb108193087074010003640c039141023840130070030c84c5422b0041112083668480524094001310c00605011650828071e363005644004020021308000082e162808204c6801492a71823b010c701000d80065164230080093128000262000d8c8004811900c218500810440003670a0690038230022400290252841010681c44001010528023148245000c7146000080a4111c520381385e0808342010a669440e70801100c1052440c48a20aca04000242702840a000000400d416890485106700120478844820202220c2af412828440ec0081007010c10044094a8ac1804311904c1a0041484b4006242639d0ac114062100222801458006818100462c104090d78a8201011b040200104025800018205800064191095802a28212c0880658940811410080110ca94067905164101048882500024462604d710f809a0202204304492b01d6040a31828808420261e2110363280426204514086cc132104002c00857e0920184c106293005845240180e220e200862205362038010e421a6900c040110282942051089604629cea08280004a3402603200cc509281882d2e015484020c062008000228701044923d04408a408f48802560a00022813c5419483108a73e1104a6003400180184184068410004810110748c501b11000503810a28a30040007516621880080122000509203860020db012d9120808423140202001d811190c80814012904a822044004091c0800582e04227122b0eb9002008d80003a40034083b905a1142102888c910021602380534515a8421488c0001000412a10352204069020b45000020081082062d040378252b1090041692402030e11370800000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x42268300409201322c5168120810868616680d808a3000c30424021202c400924194021451090001206216c014013c16c0085348108010a24a14d0e0181410021800a489040204d8188080618422e1059049000a80e0c20da080000083ac009e2c0114700883981ab071c2c30011501240000b1068812a4000a100cc049044031002320c1361203542181001004968a000e4304061001a00a4081ca222424044310680aa00aa042624542b0039430038e300200000685a81700412c0a00c20950628000080c80fc450202043f4a4041024012ca1418083820d167081ccc5009709500450052280801208621c00954c100451ac2600146868010c649008080046819c60065100940280808460018282888c0704a05081051481040824401c020d440118c637c880004b14c04400a20054320d003000040432040a0064c0e44858cd09d04e2404263204102232100d000d08048828a891252000134206940412b13a06c500020541100f424cc800c0030005988562008228146211446803152088900b24040860c800480454173080c00c4880020002400852ea88775940100c40046423901c1dc408c000b0012006b002012cd0ce0b91c02220428028801348820a0328c0015858d011088243350061080326001014842880a01c700c08290480401c0c81f228024b11000c451c9002315009100008ac2081103440344000090a7014b0a4416b50081101084482034aa37014200034190b000041b00220250000a2f0118a4484190202002440c048d0883500904c003100204c49004c6201210a3c40010490b0280b528aac20711010002284209c4c00204ea018088100104d8912d20038900002c404008028010420e88e8559024828520838003a0d0c2018a06c288033800423216424000901e4104081590090560612821084142d8401118090810022040a049606d12080d308c20010404086c846405c082038c92c809349000883003c4990001003044d8905c480141521444120000042590784410ad5100418f0f060088a520000206384018c248108c1c2480207200406c0899214242121901036c1252082000e50408607a42d222410081888409e82d0600028104021200295a8028603a14a780000503048c22a2224200a8a8cb0220a6e8440110302000530058312a08100a850b8a80810343804024a0200148822088082e7408002004582282984282a1467a088541868129315800800058001215000868c24201204620006c2020281402002e02b6405c14002c07020020913c299c0510a0180400dc0b0821103000c50a2500042202504360000a90a8110681584a2043c22800206a00a0401086004eb82126000120823d080d805444020c0090211a2011a480088805030918150410020262d2246a68920290e004920590010040040012180271a90008d3290580a4828921149212210988030449030091c65130002c82323004418e191c36081007002118c0537800110040800a285100343013100a5289d0a0800600000b820261908200800e48457000301118041c74080100180081a3980028c901020d00838405102c0c08d065811c3003202600020021200048210d03243a808105014851da4630242000a21012090d042326902450a84c08045910440402c89480410a0a4959810c052040c6a320400e15030700080040809080082368509b804100450a12090514041032c59040800042c5110340488372908001104c86a200cc8a081021824027448c22209582e0000010006314242c60040a562000a2d46207100529522700001411801c200102588854000209004af0c019418043069c7f16eea4269bda889701c68),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x40d00840108160848932052a49644500450d582c21710090320800c4250224183440238207018051801040202592520a402403c4a8680c02408d0021aa83ac00584a1288609c04451224060408e5800a1072702941a84060145108006441a0d0001ea4d6908c02000818c002b40056c2806148000c01cd404909128910022871400014c48c4980294a86c005a0001001f04251222910805022cd401018e0a001ad0405508ac9018180e11041008444020106234922c86488111030aa90000244010d8c154182204f494000026a6094a802920a4084a2c12a4288a580047824004025c838220a808de0146a12400240c2006080a40c802c44604b4160043141484068e390006442434c1020811d045490a804902401a211870042e4a38124790054028044520014029e02090020740c321600131107228120a651808005801b1248280e0001681a115010d1150084d80a024850482520520808845dc00041982090644908b0551048250816c08011108d0c3b142480250c29000088101420a11302714274020100461519103ca80ab101109a4141040420124e8403442324c0041189ca084d10b20882e08809212000004baf0505020a210448d0014b310287334302002002015d0382c1405504001c041804a80d80848c09e3211a3820200000cc22900199920011a0164007e0011690b08a408932495040e41000066361500c4001094144190028033825e412a4052012001a2109280281d64744300808800800630063540c48e0100c0c40452110246c09941084804e9d04858108388020483322a808802101061030a18923820868180212290013009ac70ba013c990a0040614802a00400f0125211120789880018882e80036270401828301041800180ce30a3b0803202e0c002820210cc01c6a016c221306641020010383150426090101820806203cf90284226118102c4818a00844d0121410b2185083042062270528908020879b2400800a83022c394002a04212e2a61201908410c00866000d200050ec1068002cc1840a60805b824580047320202280740026604033114b423445009100237080458318706ca04100a64041508100054903c5029004042406a2202cc0682001040a60087d06c0023b04409001065d4912e3a00c2100008105583243020540cc105662100b42d83808008a40402c02c2800a102a04e4210c19b010031d0120860e002cb5885021842ba200010080090560568678021806130a100538044c580381e92630020101103c4200041e20126c82040a52068a420052823c001922088d84c0110802d5160c0004460860488f41154a4069808d8a6005030180800082a71844060440124c41aa16000be1205360c840042418720224198600d04658c008208800118d00243b844801000420494fa410b62b8200181840a002222106c4e012a010028c0a081c0506b0cd50412c116060700180824a009298183806689c102d8800d20400025500810434460421311a8010a114c098020288a60e7444012a502c04b4404009900a84a10124404263c00e108031583e0800322014d045320802147aa44411244000050c62020044034402a1468a2108a38642c08203832404410106212e18003004a50d31a01289c9408110500226c2b4511280001144c2204082088a982c01c00004d6054c1c5394b044d5000008011680c520003c760408008145003157284022120e4500118460235261500b0141448224048c4fa0018609880148c10110b21a809506005a040640801800621b3801a80385a4428920488201b6040012c8a814888c890808e0351ca6088090b0e0001310c98712e8004208100308800d200525a4a808011502884c2402b0334005a0106a400910e81814045100026805844a2b00d8014144944085193c01309000213a30184c134082800525806822216a308071820c892200182c208196009044a1022644000201105c21e686a000000000000000000000000000),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0xab024089c0502022403143010200c84034e8085632d00000091002822c28f10003c0400142102a124024841eac5001002c084013008502780300803911290800aa2040880006402820d081601d4c2248220900e0ad84c20008101621004c50118894d3052000e00008080cc2430002801e6c0028aa024d021102004b00d85189c01840408021124081822142700208c30284202820cc2108040206064001258e8834444a00401001c04506000251f4e045009842042040106288840406793801ac6ba22022019502000e00800080ac12790c00005200016c640442c048221202700200214865a03100d8202046814289002822248af0a00a8d81c80141120000608306129403444410a88008064812181a1030004248000708b433040422069002a00c1004a2214061a4109110220024000483404056a24d6143811200a00201dd0b4102910006640020404714800c0380445a3100017849865121040000103822131580904000038604414411268058b0400801882446a1013424144045d080220805210a1018012c021c400c426890200066452a01410819b0102422038002fb044030020813d800440a2c02a400425024404200101230008428c81072008959d5010013902098400500c2102d894011802d0218408b470900804c004898921890a8002414010211818c2c3000209389700c200425800122460450422046021070049814126a81040849e61009b10001001041180a410ca440a10a882450440268881481202202813e1000a10298001802013020401b8134c4442cb008401c20c502890042629000d2118008df0200041214800360c2230000011218b6004a60ba8a0080e103100424800448012052108e5208018808780b2033118251008042000680004328b4012118a0593110109104a1101051c062a440808c23103040098227422500011009a07000c35089216030483800802404273220288a224000083009692228520027220c330414800648010810b0c002632a0038500c0a820820a818050e002a6320018684084009300094106618227200250a224b480608000122288a022672101200800e09060342488561800702c804400052217220c8010604621c808112a301c504044290448404464d028c4240168a610000b0002000804520c46602680f0808c0082d38842502400910009210046043808028ae832900368c24400000602183600094241000207d8800c4358004a3210048a051821c0108061a11119640ec01020640200c000ca04280043e40a022024094088b2011051208a84281129841280c410400400046c80433c9081040ab2c140c90070420310221051031220000d21002180748e48200061a1ac0c420401412000a848c248c8900190080487168810c205a00c40148da04218050010c8204e4004051cd48802704098a10800624040021011205210012a01a2811000de508200601106fa000e022120406c40841402a51330002048b2118015c201a400c0428425008220085d1011412164042b11208c00801068d00b24411411030e000010480d464220e04000010424530c90f4000462d1100e01800947101020013100044a041685dc02002802440e1435922b50101609000120022044c8412c301422290041802a004b0221010661688700009210006042c0c24093008008a8411116014a4206083000024414009c0d8a80287a892220a0048a140b102020d804602d309420020072024220901a130131b4000250000184f241a8080008038002054c0220222eb1ac0064f30101088a304010210210c80510397c52000305101c00401002b111608b8d2400130302010084209820a0210a061882007214220c08124420081010c01c8c50d80690420442059202a8a001b3c00a00041219808080003800250659488c505190042340408002190da838040220922195c034085820a0130004881022a80084a444e0080600f2050806401081a0040051abc109201242a0421400101e000478a1a20200448000005a635080b96010984204061460122020501c881206a88ad9c60b17a4ffc97a3418e6d44),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x2020096054c6c480000a5010dd012100010000324d8004c43cad9404c071480230130043840004bb410421004008280842a82228a1c9041c7c844512494008200941840260310c02a5484410000923e28841c00800091b00e4853004218181a02010a720420206202210a930801804a91a1429068025ca00001800355020675410248c04e04904124e0002908112609441008a400459c820622044748203bb0664300c04a840002000041200514106824680824520ac04980210e051e000b704120441c0220e0008810a9a2000c72c9c10001a0563208681200100a50108232180e201c4d08008c0e1a0000910196148004401b040051288898456110a0a84188212a00860480b0409452580844c00c2092e1014000635802410d0c20404c004040250a5410172d100490da0b86406004a0212110c080ed4800090100411464a690c1200216c1009222159514005070401400004005893051000a30c942148a8090e204120020c48c600622d100924e0501308048881849014e96010201a800900c215080c40fd00020211610020c06162068432206150048925280a823830a84091105101a200088307004480600300805c1304d11c6709c10090251202c300a0006a02624510a44008a80b108108014268a20054041460908000b09e009d20013a8c01602524420005150208d020202424a00859ca04808026406327000018c2203846152020092c28482400729009006199088218a50021807600a60c2140520002088817808c0414000a1689a010431d00c0295a53804082864104210420840225421c81220c880494008a86288480010cb1240205188809c044541200800c324016518211d0852c002500201248ad211003a8211b20000404659c4e18220a20906800c20004024066c24088010124481031090e2500cd140048801ac1090100cc5044401013268010400230015a40b705032206802824d81241c82462600020a8080da0804b0900a8950034004a681f01000e024328808100348618210044421628540c08c448084c31150824c000c96a308a0410901200524d202485100d8803c006020a10807918002ab8c0001403004640908a884813100601400018eaa000c4f108428203001e008d8045092025925002404841028862b49800192085046190809118818150a34211100420c30960040808a61203800407c0b29001600548a8048690082d8080a820003231209c1240d920a00b022605076812d400620010400b264042111051980404841ac008900145980523848460409124040088121b30120100021800b048228220c391cd3101000026c420ae004425a8924000052001a5085c420c534012618018024151101c8088c50201246984000908a30a8801490089822409c21122010821042104130a08100e52d6a01805c610402c8b4280014101880f4088820002501421832803700c200528c20884cc3004804a70012090a1a48020254310e02218c00007063013200809029cd080292120203058820545000211252034018ae40025c803c868000848314101500228b2140084084680a880112845123002b00028061a02452048041c8731c4590641d008060030091007060880022c0450444810a860e20a80a5648900543022610b0234301820041442020005f8118085421804800ad0204034b940490c08890086405031248045a23003189182002410238480a8942149862800450648d001020014010705001454d422248041b420024184b293144100404800095b00818442420290030130e82d8490445a7404152852010100190102185841200d6300014043a482180191080d25148106809030802a4208c102828443510c888a4500106c0110049434c04480002c38188008591c00380c26208405280400240b08263502c00041c9a7180022ca8408800382201c1102410768003c50384200c901a82512080b120b04145002412000200010a90180613306ee020961102230209cd1001288041148324c084a0003924104903901892041533020556000c000029d200b04a142c4a900c00864a8422023020210272840202c0c0c210065093806c48080801c108a3e2480004110952a01846032010c148020801492451109d1c1049c28a220aa1080a0801004310416e900010e1006406200947011014da9e119000d9260000400042405d840528000091b19503480202258a17651dede0cc1edee29ba1468),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x8924292822003002089940430024c202406124b08c410c42840402082d020004d43478140ca441680c680040242011063008140904124520427890030050100400d09b4526b0e10000c085800310663051380f3015400910025846101081944050240251445788609421238e110200140d020ae021900043801009841091040282c004000019826c01440a88ae00901000007900614db0110416c5805e0b02481068002843a10a41a04049001902058011030de0085f058001913000a0c900d201092330808042d081400810a1811a00318806108206b12b109091174040008a2212e112043005a8002ba20000400912a05100840064f4080481618080098228048184348280021008040a7042920a2c4004d80800322020222a0141608014108a1060a440a6046040214002246001808008008a3d49a0001cab1073c50980100080490801801ab00310074819a61840a3001c400820844010a5c403002102286425d82a41444208a3800a101219e0000101a08582d1540022403975800060240900d8860102250000c024f70002798420018841042505806200e000900c50364485421ab1910c450842010023c48222858160c02094818ac804081459a80a080000b301140210733218904a8008e26404040326f603010400100d0004dc00504443011200010a806c6083002ac90124440831018a00e0102000143004e8004c2d2404605850540246904819400604c00030400940320f90480660810e0400825602425421450944001440060244065012020232514088408a00250000064412044a64f04a4c02c010000c0a01180b00484403009c00441212084e240c13c1c00d8ba8ea1000330000840420a201400040a8226280804ac6ad5990111a4400020200800024a40838dd64084140a223800002c080104b886000a1e3001954082a30021420000a9520cfa226142148180044852208a9581002804010e2401c10100453244646060a1c08058c09080604603612a411516204c410830024208980625881130203120202301829c1dc8800000203080146a0ca99e005522800020a040d28090292c0a90100108002160884100041280053486a9e80041285c30130404d209805428210163808020c9549e0100e0200016a401001208b048422a144e802800588010322d94400a0d091280d1c90304813100481444709002c31cb0422d84000130ac91890040570986004a42668314009142050880c0823c00550a0428091e1108489023c51c9444200c40ac2828200a0658508232232a5005e24034a61010405216210440a8a0042d404941800100090002d84145000800c8130021c01255008b000e40b00105150802231001a381a052003810400548c849092802e00264a04d3423010a46650412a010490121000400589028084602c0626004402e6c622982808205008b05cc0088810520c5b2490083014a0041001a4845b0108c20daf086112500198000296003af0800820050a1a00205206061c30c02021084800910908905009025488188020c80c1114008c1804110b51c1040e07d000000494243001000896088498102034190021260004020c8400b04c0d04040144640482822881802a800822083c10122904009010441438541644a70012d8301100a3c09a801004404420a90140084d008210c21030082f02050813c820210042c6a384552b08102e3200d001055283d0000051604d44480a000101003864902e0ca9140100a8100e02640420011822280a3228cce0a48430091110402000012200e08e1b1a06800101034c3218002002a428ac8a08402421882bef005008022598310840500220300110804c26a4254a0000002204fa10202741040384bd505e0040600070b00d02000141113220c886442d2aa20603044a852811111142020108c150140044160130262198e001c00002301048110418904024a0190162439148b043804643085c0e180a015a012201a80030110da2064b05a0013a2801025920c8050944225800c188c08a1600183c0805942106d5c03413400045000430e2189123184a008284120402c0c34002140613c040a100a88987053091400e2244020282d84484615001d95a6240282220a0aa04000c000c830292f2410024122d10833094c1112484422082280422648010805104c30803180008440021d9223c0026241000c2200004099688604a3221aa200010010d01a400d8b80026a304c4501840429021a44019d80720030580108a12f1043000064872e000e0001104a4221610044200040050cb331841548001008254204a7f00214a420016101b0c0034508c00450018e0300404c40392127ce0880c40386000110280000283055580109c60a2804c205182c181044820518958490a9130c0760124a0204293014010d0831a0841000004d28523786580b0248451480ea90480350119a00013345820a000ca02919d004160948802104c902434146921202004a560540101400a01d060224020c0ae05d08020193120c40212ac48840125c0c000c51004028c8080522064237043101032040a08f01880645206c206400180190080a4c4805000013f0468048504c419000893548e120085184c143e08402c01424c0b21207150056c00084440c40000308451100238e11801c808048808001a88144613880b420200c0a1008208c8800070628105002a0c017287206012344400602608218a110dc3a000a203a011a31108c2000406a501800814414004524b029c30846a08201053900000131a487240186982c906428004d468d5f663be69680e8fe96982399054e8),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x52b180400208508815400203001410120c44100640b1d0003ee20a0126208328c214102ae09101300410860c2000040a000014140d0521380011a0804008300a4406004112402068031100054b05401202000b60c420520030049a416e44608039d040046480504000a802000879008e03220467504e5880528880d26002020017205898003844801000028218a4818222500120218502c0400006d433a81e18cac4880408858105521119050000080208a600200108049010c0003440800bc70101510088a0021028c001081108281a24644000488088264604204672adc4c5200c18111000ee500010454801801c0a040002028820060084c2681010c00a9a102400211010a4bc18069308880722000a6d0a4420031201021d85a0002e014090e4a04d1c2c10a11000c4eb901032ac9250601982120420352008000000b80e041400524d80108524804001441c80d220400244300214025003a10241d04368a8010d2104c2285827048019e123b0080048242a8fa00143006284c14b14110004077ac4722421048001042a0209c00304524040020b120490392009a8c08804a80050d68615c0982100a8120048000200f302054440b001044290804200822210001142300f4c4a0400053368804034410c01d2011f004503604884920084812b41e38b001cac498414000381f040006601b20c409140013482eb8a104c15005114f0b2280a100951283210c0800a02b008c12a2813000041043008209480828180715200010040091100cc00400a43822080842712026a0006000810490013400204c200606115004010003c542838c9228c10101b49c05402880819810003092101220088201a0000a4691182068220a810112018811800108204350087040220c7024671406012100644c909940b07201000843048a499400140040048146020202242b480c5cc160d6842056002c04400014820c4010086c00420249124948082810a0300a2109100c800920000c208303482480419020000029a108014601c8040504144000881048020a100394c14000e3344481240ca22c00a6002d2b3040080205880012020204074450894c60004920140120400022100004370a1c608920d0342850a02710fc9000825850018c231a1d07092c2035a1400604820100b5029042b816000204040018004584020438485002269030009008464004040a470013018082005134098401ef12021d1a0850c04a02060cb02098041040148a000090841426484452a050044a104bd00f8801900a1a001801484c84106360542a4c2398000080c103a406a12c40062082000078202a840141020400200116320200b041a0080000195479180905a42000204008a1060108400040a404005489a4c000830281081600000260a825468320438000900004393815020252084400600043104004008008848514204c0600124801009f00444c1003c06002146400044002824009c38c4302040483d398107102088050c813164097c11892132208111201c9001884c09438258a10139100a005940044046bd80e9cf8800d278200000122175800742800a0919a9108c0a09268090310342152a405502314641a086128c82a041043884a01085ac0a202050262001464a3d98516082140b2810334200102aa424514963b008050101a04240000409c20e05540008600000030048c242862a80403808062124c049eb4c2ad8049240042482000558a009560200600000288412020263000c442892130285145902012886a0a42120e24300244c10a08406a2340e458e2280630540214640200334321005040008288902041021c20008352c8048004442100308221852080a228284803101eb023c02b018c0008201210813094c3b021698ae6a5002205092e1009005008a80083020400c80802c0221454049aad58d88020c1083504100204204474236614001a9148a54189304f3409809178210600922c560000198c940d07002a88082051383440cb0ea08051402241d001039020208100006104918143868f02119ac484910304c502000019085640000a28208220400026113400ac08b2233960840188948842020405b6051034009200905e4f4101e0022092182cc8a4000c94000830004803e20c2008844602056c802a022c7100d970ac0218002610e088211a4c50744c070c51024021454017800040c06034984728a0d801544184c214052081664022174260016457088129034012021080450421c102408a0d8800004060a609ca002100401210b802000c10d00808c11181001000200099056f400018024a018e0e0440060000829089120004170703000e01280501872428606a28c8131223c050802442605c05b090d6001158204010002021e064809a0408800c42414012405c28c188489066004e58060c61091402022201421002b06b8800401800246032101400000142d040024002c9883100905010b08c19118010085100404003020864851138a22200e08e32e8308000b1450808202889280b44aa1108da868026906300c250a02480054a00100004444046000002209080804b010874880a00d0485004000082119112285408401d8400300a6040c6b3000040d105c10011b5872900014740db0e110910324a3044cc42012000c4c28000a90811020ae10d0100008102510990070517426410f2398020084051022a1e80000c11a02421a9e20534ca084690240768108380980a46400c9c844190148000c700042221069832210000070064433100e03148092368290c20067041002020dc100691081140211009108a02000442117a8208a51151206ae1a822a00100009c102010104005c46c00b0091204051d4c7a18001812202893053a00886404280882915814c0a1870000980181a9ea16120e0d0208212c1d00aac92101828c00c2401300620400028100805014663301692a0cbe013080048402400b01d0a12a5d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x152284a800010de480418d800010408001004c41a138a41110000080084034550410e18000808149110a988cb10570409e02d000000434040071084152990c88c04840802232888201a8d00d1c30910506c00a6a40052078228080188a90084430ea404239905204010a290045215045228000081a086084888220a0842964202c00082548403004028400490800381004086121018824621511038161909018810a285110364a221c405410880801a14201c40405802015048808894461080d52812b320810080252b0b19048803c890420a29840800202832b706024d34908860220401101106000a604610a44600904000054110e0410192400003400d148763810100121021988300c0112c5040900020cc246c610a00011420010224013140005300e0082049040b02002095a024088848082408662a0091100380012110404004b246009d080c502da4832420250b808401989127380485900186b100814414440413064a84018b000120000d9804c21200074242088986504a34014044083002d01217c5828a00485006010021cc6639022c1b1c1492030180400c12c0004812002020c09401299a500035412304286238a910b10520c28928800eb20085200d58bc48d1c0329000030409a401010270a01090a04802248480a404023048c986c0008a290c5d8105154000c00e0e0860800000004468840403d808c204a8e0d00204840904d0e59400408895ea034138150284000c082284980480120d0501002005ac9020a4129c7051a0a4000e204048e021414018407160d00409380880000404ca291f80c880b91b1140008442900402349014002152088b201020c106024201960012d208203740a208602012004000011a828100104009205858119000810404862820958890400100039160223c04200c4c0000a4f08021056489022b40460091451a4b021c0c42ed10088468ca107082030410466a004412541d80804980c58400800d2851b48622dda04404703f0082e4090041812008611300408285211c20000004b8802080214707c0252108302c0450720b18022336430808012d0050668841183448aa84ca0062422152011210a01c68a1e02421004390e20035a02a49006422805a280e8008920d6140784800a808c03501024130044206a218000150050020402003c00619c00008224b0a249cc0842803554021d01280181000c7151c6a220808166c4804983402c0330258321701303c020da6908806208f150013104108128203d91e900029224c100001446d019542090044362c781804840801a114744210bc2510c2000420248210d601122084018401201bc46040a30c2690d918818240002c0942948acb0149058859c880000103901106a24822510105400a080b00002018010ea42603508100d0012a8a000202802000c262538d83002512253802490408009003000001da09c4000090024302488ba620416c81584002700622c0c40011514008400420c114570a0444821100482002894089001811006081000069c68404204931006800801b0030880a65136184001003b060049105c256a18309e521054c00048634080d5701044048009006482e4002070040005404d001c6820b1c00590150001007020013a09300480190110407558081630900019504253c860c2b521d044900306e0040010c36453280882006c00800b004649021010b1cb0000408300440c00488148a0020900442091102875144182100108014544001181a2300720018d409b410232e88920612004800011c82d800000600480081049200e5224520060d8e52321800200a0200028aa4005804085603212b8400c0200006808280150404522092ab04404e040000089cd08d0494069a894a1481a000120c08c4d84b21862810311ec004010c010822440358420920210002184531e8421171442c00810900c0f1a361100482154c05b1140000419224a0004bc4de020a40841046400547882300884b2d8201e064074260d206601a0160c90091b340808222b1c547180040c00a405c20155600a10819492286922080001cc3001e002010200500540000c22b02110064120405601880a800b0f014358248800b80a2d00a21300492a02d6002384e100421203c28b1c0284244025422123002990aa89160c4108b305005a400808613662200c682705101a0608425201d071420082008e900000021c4250a081007443080240c1004813a0807e07101102dda23096c50a58008010d180c90080dc152411002b31041060208704298b1088045ba1181c20692c51448031016a20489350420086928000191802101e220344e00040010488d4820a309010408004c40d0d024801040040a0ac4000010024020308228176020825a40034c0212030418204026888254200141496201004a1108001446c4e808980fc4a2190100000880e4810058347010c0141420789010238001282c5071ca41282049ad000004050582400900c90a208180010a0540f41602bd488810014d385904810902005830a9021880de010108b110000000083083878018001545040dd184a288001b0c989060010128090922009028484028720404012d810600004a601c5891e8d5802508026b8008a48a1825046844a8e230a1062415600012cca40148182020024090001a4180100c26024941c6c1a204e3319c200403005090028a0d1f42405a0060811014016290530c808212170002421900cd80002400068c010e9306410111411408046b0c004d0900e72448cc01080e85202126092da0518085c80212690010104424000e00444802a330812080908881202d48200206810490208038065000146401220400214400028431b121982000481051a440180608cc20424004040e37094580160000124c041038441500001048031128431032800304404401022030884d659203076a60a02000810ca28210489e008904c686a520080408266a40a55808431048880890540200d01011c02142c008088495011c22293604450a28408c0484c340e00454231208c042430810040e0008490010a0100601095208001a02134a10828220889083082c080000a251054251004a2840102d04ce21012b86110804a88c0080a20f0250012b2801b05044861c58058ac02088a6200081090188984ca541084700101610000105a03c81075046988ca8444940808000c30410551601080080000444128e42c11900400081040000d8c10093d840000a90a254258b036d543de7d88cc46f9ef0aadb03468),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x4e8019d92420ab906a004120000820d044c88220423121a8024104890c0a80004462849000200084155401421a4418040610874248508311090204080a2c39c811b011209a28c6402e843408b4812018000410c0510dd6808b1801e39409c4102204880400a0716880a10c520870689093d01388080164408a1401800d004089482d002044320803c2415000114041000cea4457800ca607800890f841028018891c080070410668511206c00020288904043601c083115249963021208849380140902640c0a4808681802660200082806220001561cc160092824caca820a088841340232900528016220a04c2800888080605c2080811400061b000004a902e0c220a825a21c0441038446106c40152083206100f014000022d1c280112530e8c010540050005014c4c00502420c01a820a008802144640000089804ac0a803010304c3cc4022400ca1400bb080154038200828818339272020a2504802086016001d02440131451210022b620120638a04000022a8220c4006c120011c10888088c01200020ca4048882c10e404d890008c803c28101142a7188e02282001784c1000a64010430d068800840348605f4c12480219490018300863cc81818040000a0a4084c2083b443952020410a02300002004c4404a9a30024986c41184290120b40802446845e8702810660404a63410080860224204a9828531009052dc021902cb08808049a8105068001200849a29c05d00d42623012108000004a33280482842801543868a08058400050c2e940822710400034010c82400916681240109701210846402d3842014a0a056610400f06040219c390048e120440172644400000089208de1868408672a20094e001886810c403010a001c2626c14378a815c108a55000d2200000030a7cb903681a0080c42a0014061b051001501c001028128c882482108c80230768044040001504898600030440494404a0086a1009908ac189412bc8a8c380b024401400262010283ba0d54088030e040882106090102c800185154242240408878d0421420588d204421c04600ad4280118081904009855010946ec635a10044400000da018c2d41a1150c1310000861f43a8472ab11e4094050000653c20028022203823d90084424008901440080b00904a0641131205042008b2290f028e8a0721802004484040c705948c00a0ac3002000064007084073288c0110a421003b40d520604083281c28488534089824b84004680ca4046005062090c02580322602604a010005483c80020423878c12010099041542082da2100c00e80801322229018e8a944880560140c4e0c1000401201d2d00a080401460110c1c92218f88c20026490a01299849020b090016008e2920088800420004c060ca81a4040a8a820045b50a1c0c200263404010042041242048202b29110022100020502c840438e0a80018390896500d80031000002e4403234000000884200520340038e5270e00190002248000008a040cb3c0020a993ba4c84290015120104d275030c8900229114a404885002b264018881ea281234038a0c5a0c07a00000402b00147442606900681022c0c8b124218f962480410c0c882a0a008002109a10f04b384884a430fc80004c48402064000081008a600012025009740a8092010070f912a0e41004881c19a90040c01a08800300606b0100498221510c0300a832c900065a530184300214d0c040021850a1304870013a80204040420c009384744016291000000210253a27924000f000a15044a040400402804c980410800cc1cb40ec1222200000880601884020802c08088046000a0d28450011444ea044102c080a490222800472a31003a08c4da4c4207244190484a44c45a80c2220408282c310018400818169928c4025a44c1002e291032200709280e2e0024101198f50000b460858500b00844081502457381a0cd2101255aa080640100a908802c01001211658001450058412688009604524cc1200b03016130021a85034020490a90000040047008e8781110d40101145680c0048943006001844080f510508309a230a8250210188800885c18881400500020104b105a0408286b84b00891059486342208040304300004411040139962be2100b008238504600800100949a0560c004030310410241804404b45a036400832001000c409d48000e9484a02a098c073548111ac620504025800b220520400041204200020ac120029c04848086040609829509028c300108008801202c1b2284849442086000000820128a4405425280490800c8d94114150209cad2400c4e00044180411065e39d0800007108207206206820041203184000482001851c0084f101b4410801010a0070c00d40083b1920a82c01e54480881180459902a470431040a2100080206aa2252982a3c000064c0814461282ad068600280020005418000300303009a1280208829c018096021e0242304801108080141894190089b000e20814c1007445004488400108845302110100220440172314604002808a80392209122351a060628200e0425088108488bb040b8050301a05482900901822350042479a414a010328d8088085008014099a40c1808001cd80580802801b890024888600401510027700c74840201509a000890222802000104a51008004c190800104c942c20019c1080c102d92001402166820841803c94104990a0080d1801c95085199828882824840d820d202008273051090041828001200236688808c10c4001408105a4a090400b1008a05c08c9002100c19434004f200549d1389060021c204809508205940380a30a1860c266025013e602a0002319740f850102030a1048089500000068a1509242427008a0e40210200c6876c8002900341010c5384000181e04f10ba9064d4940000ab001a0893810000aa4c08660842090086840c0960a84471090b493660061906ac001080093c020205080010045361216040865c220012140e64158108210c818406520b700400c11094a9204422af00044569090112120002110b2044134024009a352e001985405700008583440c08047021804a7a000da20ac04a0a00000204840d22a69164260013c0300654400010f0140c480850c9c122004400ab000001082182ac6408a480182060012ca12101c2a4a9128c198454190ca81806a08200000a003018440d19022a1191310a10060000a0420208a10c120188068020445418000a158a498034100400984a020645004101c8c0128060c0860426230050a0141b04d18d80202012c34c1402d2030566c40840904105150d2002045418da001c4500872282940a80024248045080000000000000000000000000000000000000),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x2086050464e00f000082600610312002b014060004d00391300225200881597800270c0326d9020810ec03060c2381900012a20101222ce428069881140000468a8b30404100206011448080020a5002888929642001088105d985200080400341ac1238d8200048411a08a020804043038a02a040200001f0881068551c00802044004c001a00ba2000036105d04183391a00a6479045008024021180883a05848018046484030004ea3439440ac821284046021a403020420582182040114440b04358421715003b544c20044045106188000428820402890252b016ee946b47f402410020c184002b108241c10014306308c7280a0401400400122501032c352d32223a5118c0199008a43026052024b840c4843000d8081615001122004504006c012ca08120c2804112528041060081e84a049000800874140820409d170a160a225308030024800074b2c002a200440a18c0840444880390002012081a9361002036a0a200a2008124a01a0494804849800040613240261810003428b1184898983282291004e0cd0502143402c00502060080c0054880cc73102268006361800842002d4888320003ce02000900d200898200890cc17010804434040d0a881a8044014c14112000b800010280b42680100021040c40a012004d84d232504010e020c200bb39302809080400068a80582f00103e34401000844700040510120005052d89a8015500904820010242085203a008d0021212b1026a2120409880c8401200040440433503450802108690210a0601037480002cc02a4088004402a388a0c127d3010000010202453600a819a228081042c41225a0200b0094244608012105029430410d002242802521402413da0118084dc02121804c2129680822e0a0020c42006048005d10502000e301784209803004008002a1140a1a0040400800212022002409ea0329304a1289825040361082c4280425301c3b018a000039900588902800311c0156208200800404168188010802204184c79c04802450c2011c54a1e233300194171c1084044002b2a0211008a25a102d06402c004003045b040010916184b800016020482e04700a00842338e0483170450430051a2a0728207c20012593a80143090000884825080432604482c00004494608c00202183106048a942020a0a000000a0a8e91210184103144720811017241cc001200881900408009802a0282432000004030724a3243a28244b02145a220181a13246c841808303010000f0158004003521800202c14088a4e409132240318055011a10fd080c43812008a4162416001210a5001540404705011c44544e870000ab00508620113620000c54252a800c600c600104004a01d1a8006929804a0104041e0200a4844000668002c100c0313e0002c9e89c0c2022801000149c052c9023420344b0b646006250208021506101323227040dc0400890881308f31004130053080b830915043a58204489209220140248d622100d2621114801044108410b8b0207281d10540440c02614120d200c4a01c432098111044814ea880a10134431a0a841118094042a00001082802012e2080c103850080270a050bb30e0080b8107a05072101000044404a815486958000080344080208048130934044022049425a1900100ca0250070011461284231448c2205ac00a25a8c004081602490849002914b0130ce14014aa00000dc0864b40a08209802001715c00808410058120048a360340140e02404088a90804218500400d032112516c000a09204040040a50214102088c098402114a34122ea800a01182788220000298150412419f561800988d9520404400808e23120868264c252a1485c408804068211a20e301a00282122014804648000300a940082980110450a0400c78c4059202443c10f20827841e112024d0118f18010285104400ca08414a80600009310094022420a002c063822c400b01008811d0942a5219320b08246238808011010254d88c800c357cc12410540ca00002208f20c402800aba241629442010c818882041460528100101024828001b4524426058010050c210084a88810120381401603628900240d0041080801d47400200c8208281693081d8000022940143986406944a0049084920340810018ad22801ad022189146210a431440070052029824004c2d214902201101648640900820081160080000d4b09540a901110000404270502f040680803866e8502872008050e04180823a40204a08400002a101480c4410a82c611640428088b9409104440c82611c02918025824143201811015045c0a702068e8410841104009444232580422358920140224824891020d2e10544860e80865006410046788640884880101d81072262640430542008205230031368691602162049a501c94000400a202181c8bc9a0003e460180c1a000b30001109280203c1010402900ca4b000ac5c0290010400318031800aa52151800021644023085006a800070b915111c405071010154005284240034123412880240e118085f842c405500c6012264481392888141a02000c256401000d407800040606080c109b12642c0c0202d142069120a2e126292706010000026120a12a00c80081004c0880240019c1274044082711460410c04244b8a82800000282820214a89030460c202001883149100001a0910326100850090880004861400ae4d240021f020a702a2c50061051074609038e6210802807103a090203c0000e90c3448400106d106001001a01305a002d2288044202a6a0011010841c7414c0066623c2951c4021851200901cf190c10220084009c0b410100080208235401c46000a0488d004c6000028c06e1c0652100a11a08436010520c8e429064a602bc8120022024200080101002c281442a00080100600c8210f4063800205045d000903002118200283a2080b4a421900c2420159080c402de41201425200a1220058410614a45042400831121480680202d22411a104080a02cc0a80365120204000004065f2418288e2a1110008812a019a000097604030284204b08420085160566101101000240109808c8102422b2046a42420058802e025082120400209048055400ac8da50500024045010007110800401162e04007a0d00a8b0001008480a064e6e80218283840105262590d900240281181042000400b21680a040000e8002441419401100ac08a8581016110084074198488020c880258048002038e0002608895a00210800c363000b2204671988895001808030205001a016142050598390040a20a60c8c890c468a1600040c32012643010200c9090094902c0292408022802282b602004364ac0824020004e008911010818c281100222001a6970000920060086522283428745c81060814170800800490290bc080304100a5244100a18240829a401b001051002244005434080c80061091810e9202503206128804cc018c452e22265a561a604052240010014010280a71886306140041c120846a0010c18200412017f16b14bbb406a52048a010208a100008c3045101100219156e005474210d610681114401020c20d0210206012c2031010a4209a8114e162b9004601093100c0090d02e0880c4201200805104d132802c4e60c105d0436000022e802c001901110200801c550b040887c000020102a028e06101008202882c410900020d8e241ac1600100800250cdd040884002134a4888a00528200080914403020041010668a8b1000014408cb00a039a22404022a40004c0e21830601b8408204db2601872000f4d40880252200644e0059000341406a002460430032080007803931050308213d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-83505) 2312 1152 27648 256 classes (44,47) 575 569 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83537Form4

namespace FusedCofactor83537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 762053130) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83537^2) : False := by
  apply PowerfulCofactorCharts.exclude 83537 762053130 290 [(-83505,2312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83537Form4.verified
end FusedCofactor83537

namespace FusedCofactor83561Form155
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761907207 (-35511) 75640 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 761907207 1152 27648 (-35511) 75640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-35511) 75640 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-35511) 75640 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83561Form155

namespace FusedCofactor83561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 761907207) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83561^2) : False := by
  apply PowerfulCofactorCharts.exclude 83561 761907207 290 [(-35511,75640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83561Form155.verified
end FusedCofactor83561

namespace FusedCofactor83569Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761858582 (-82319) 14400 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 761858582 1152 27648 (-82319) 14400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-82319) 14400 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-82319) 14400 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83569Form25

namespace FusedCofactor83569Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761858582 (-54769) 63120 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 761858582 1152 27648 (-54769) 63120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-54769) 63120 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-54769) 63120 1152 27648 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83569Form120

namespace FusedCofactor83569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 761858582) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83569^2) : False := by
  apply PowerfulCofactorCharts.exclude 83569 761858582 290 [(-82319,14400),(-54769,63120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor83569Form25.verified
  · exact FusedCofactor83569Form120.verified
end FusedCofactor83569

namespace FusedCofactor83609Form140
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761615571 (-44409) 70840 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 761615571 1150 27600 (-44409) 70840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-44409) 70840 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-44409) 70840 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83609Form140

namespace FusedCofactor83609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 761615571) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83609^2) : False := by
  apply PowerfulCofactorCharts.exclude 83609 761615571 290 [(-44409,70840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83609Form140.verified
end FusedCofactor83609

namespace FusedCofactor83617Form76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761566993 (-72065) 42408 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 761566993 1150 27600 (-72065) 42408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-72065) 42408 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,5,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-72065) 42408 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83617Form76

namespace FusedCofactor83617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 761566993) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83617^2) : False := by
  apply PowerfulCofactorCharts.exclude 83617 761566993 290 [(-72065,42408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83617Form76.verified
end FusedCofactor83617

namespace FusedCofactor83641Form204
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761421303 (-409) 83640 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 761421303 1150 27600 (-409) 83640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-409) 83640 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-409) 83640 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83641Form204

namespace FusedCofactor83641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 761421303) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83641^2) : False := by
  apply PowerfulCofactorCharts.exclude 83641 761421303 290 [(-409,83640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83641Form204.verified
end FusedCofactor83641

namespace FusedCofactor83689Form60
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 761130132 (-76489) 33960 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 761130132 1150 27600 (-76489) 33960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-76489) 33960 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,5,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-76489) 33960 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83689Form60

namespace FusedCofactor83689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 761130132) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83689^2) : False := by
  apply PowerfulCofactorCharts.exclude 83689 761130132 290 [(-76489,33960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83689Form60.verified
end FusedCofactor83689

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table83457 : choices 10432 32 [83497,83521,83537,83561,83569,83609,83617,83641,83689] #[3,5,13,3,7,0,3,23,0,3,0,5,3,0,0,3,5,179,3,0,0,3,11,0,3,7,5,3,13,0,3,5] := by unfold choices; decide +kernel
theorem exclude83457to83713 {b k x y : ℕ} (lo : 83457≤k) (hi : k<83713) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table83457 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor83497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762296490^3*83497^2).trans z)) limit
  · apply FusedCofactor83521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762150451^3*83521^2).trans z)) limit
  · apply FusedCofactor83537.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83537^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤762053131^3*83537^2).trans z)) limit
  · apply FusedCofactor83561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤761907208^3*83561^2).trans z)) limit
  · apply FusedCofactor83569.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83569^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤761858583^3*83569^2).trans z)) limit
  · apply FusedCofactor83609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤761615572^3*83609^2).trans z)) limit
  · apply FusedCofactor83617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤761566994^3*83617^2).trans z)) limit
  · apply FusedCofactor83641.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83641^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤761421304^3*83641^2).trans z)) limit
  · apply FusedCofactor83689.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83689^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤761130133^3*83689^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor83737Form144
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 760839239 (-42265) 72288 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 760839239 1150 27600 (-42265) 72288 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-42265) 72288 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-42265) 72288 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83737Form144

namespace FusedCofactor83737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 760839239) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83737^2) : False := by
  apply PowerfulCofactorCharts.exclude 83737 760839239 290 [(-42265,72288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83737Form144.verified
end FusedCofactor83737

namespace FusedCofactor83761Form135
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 760693897 (-47311) 69120 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 760693897 1150 27600 (-47311) 69120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-47311) 69120 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-47311) 69120 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83761Form135

namespace FusedCofactor83761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 760693897) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83761^2) : False := by
  apply PowerfulCofactorCharts.exclude 83761 760693897 290 [(-47311,69120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83761Form135.verified
end FusedCofactor83761

namespace FusedCofactor83777Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 760597040 (-83265) 9248 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 760597040 1150 27600 (-83265) 9248 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-83265) 9248 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x129c2008121012002418024cac344600140830164280e000180521421100a4205120322800209000e470131300104b00d30a0080048a642140704c5a110006881040a821104c851e0020b8c9c020184202f58002020c044010088501c4144918572c0300300c882422a0a8c40080051700c8200424008202c0840c302100008526621426c2814002629004a00842030180d400d048820011208c4800a0008080b9d152cb180620080a0024032444210ab82408146802c00600161240864860000416080351011802c40c08c41200444400c4404212c086b2128101023801c08294417910006a28048c308321a021920624020382cb03cc084040100042020007915c24d0512140001208001d0614a54409194540028059a01c10010ba06204c341800405800ed48002012100c59a000458d90882c48292506e0412200868018b910441120081441881282280249088008a09307c202821042a42017110305d000001011088483844081a0aa100a30a60002025080220087654208680210427800488130a20007a0c14026036294042022d0298c28208823012551a8100082040350c610082748420b2281205d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x120b8d3a172c7412924644264226249b91a53430b29627063ad39009cb5c61f341a0528160b3e2a11380f01c8854b20ac230310d4137609420c3042906e3ba85133228577008bc1059a083d10cac0a3400b140d4d2c6e10db0876349c7982073810678ec92f4446222f493536908b874425b2a82876a9956e141460420b5eb410819d08a08c9310510b9705d28cc52e83a05cd6c224436b3a01991e10021e2661a4803f666fc012501511ec00de22a059068c842131609a18963f123f1a46081da21060845b81a80b31f33e334050ac710481208e352728b240009345398002a6f0f654001c00153787b2a000ce51648001268a725638824090471a9501663e67c6680a40ed10830422dc0c312c7e247e348c0c8346421098b04d02a23d801bc4540d2401fb337e009283323c20043c4cc22e6b611221b59d02e0ba5198a5d074684504649882885cc08416bd68210334143b54cab70a0aa6d21170e884b656497a2231117a49b8f3040e7020cf1c9637086d843b1a49581468016281a9845e082cd041e8847750a266450aee1b04a1061821483764158460621a82695089c0780e442a7e68340a502c167c31d69c804e5ae307234a6861652c4e492322132113124e4171a742e58e8248ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0x16d60000041490045a4492000060c985e140a213c0650408cc00201411011434117b00370c911181108100900836018500418350914820b8150982912b045020326701528214060012800468024018a00850828c2115084800e60a72081452840ea983241205a000a2120be428b38048980024080085848081130044241220a08400258420a2a000a02820083828e600333d906220a0028886208080210a0391ad9024088648019151400088915800040003c0e003905010807400374020a8001010000804610894ae04000000b3213181c8a150098100408888b04001871e45818460a021d0d6582201080408c0700c0404c51c403470a0392084051549c148080a506a09a34032a010c58084c800ec0080004c5814d1083100a901d008900c0244a2484110109081010420c961020c020610053826090338e81f00030405040490020d41441101020000ca030c1ecc020aa8c51820490c0040221598b92190120c6910b1888e809080030a0076e01e4c3a0c811b0b8040112750a00545170082448d0080324080045080c7684a4070944052001100c8244111507024105c40505b11103a0b4c69010c401263220420501b0b40a491232401b9c00950014034008441c0f14204002304a001100183180119408c030494217140a02165032a16a0a00097502321201328026020010420541b002010852297c1804244221b0190434086018010808aa200e186901a4500010a41048643010602000020d334530071520090ce488012900000000000000000),
      (71,37,5,3,0x1164729716b1d977f,0x5482108a122d5104009312688c818048440055154460081c00512041a5010c34484850507058906c0c0a0c00003111a91110189482580802734801218824029809641920098058b00650410115414429003d0033406900145110cd044860014c2440808501a121cc6103098e31023230640004314000c200a4350718188206d1b004132020a086414020e11418a000a06f0900401781184580889c11881803220842a8000caa146889000a25d100008d0d867a04ca03800020188b010050d9281218487142081022640f30008240a8681b00814680b858c021561408002243c05e0d0100040d00639000c100588438a523180288805a84a015a0aa20009282250101404804829651034560800000321648bcd0442a40949801b02204214311902662510100000844009ef500c1a04858b000702021e90090b16000e04043d20000422004f7a8060d0428623204cc4a20202215204a4c00d81102c1000000642c9179a00a02402414b2881a2ab4154400125044a022918c0144402d425000c720018200b10871521e02f06808002068170b18042ac2810004412054340d8040a340e284102044c81e600058080286c94090c240cf4099407000040314800512e880004686c410855000195428d1022c0444e08c40c01900140de1200802f023504320a010708a0c5031040da360082640418a0006100521a838c131c62046460c800080404280d090e6308182219a0890c00298488801e8019a034800a29600ca082022a82885014c04b20c9004c02cb01004e6900243104801888d488880c4a4120e0b120d818141800020d280861a24242820aa2a88c0103800a244989344640c0242200a9042114245aa208001164729716b1d977e),
      (73,35,5,3,0x1eb22c742790b8d135f,0x1a2a2202002e0e40f14532b112b09002b80881b3810820893c49c1024c1411362e04131600ea0d0a18c43c64d900071c3f80860b8018010e043734c0b1cd098832e14084482c0cb45010131980df0040701261d13a81e4839a0d0141c641821c2a48cc9628a0562f40155f0001093005ad2b9471c2400c03780ac29c561e4340036a708d84ac5012689433d006c22980c8410c448193563d8482846c00049405ad000965f526b1d06530880001a2056e0e3513880558c112bcc480844c1b84b42760d242878218a56214185398138a034b0009988aec5011544802013014564c0c8d85840c94a80ac531c41117810005a749b0052213a2809cf50aa1916891042468986316807152e88236d198540921e7020ca20c12b6954e490924621e15468200d148011b42dc88545312a0c16aca4182052614c4f132d0011501465241b362880000430ce08aedba8839861000008a366c1253140544005a6479194325020c129ab4182a46515089da16c4009458020b1543c231248493954b6a41822982073c248150cc5b6208ba54700b4630c8b1210448b44c2a8579c80a2e4225006c972d00040f44411c651a80a949810d0d898193514064020091544051ba88cc800696028e40ce50c1423528c20f0a12583721690ec191080919ea4418d5008e456383b5022c00008865305c6b257d348005ad01490001b10a090de3564c09118410980ca21b005e6148b24051a90d8872b6001613c351ca1a80f60180121c714ea5ad0064840007d54017a35028a3499892a1c20c131c140582ce093c0ae45c3240701007d80cc64040516981a09108143a608c859c68196761038400c00e83080fe1c70004d931e118c28582b803464103a364414192041c91e48820840e6c0880ea00486a446a6514781383a0020222a2c000000000000000000),
      (79,28,4,3,0x130b409e755186fd2f37,0x181a0101bc15c48588441c8a94c2009a0214d580402282010200100425c41f240464198788ca000494a98081041481e0e7110000484400c0209a80c103000402c8281104018a15fa43028321410014895e0c23501405122144841986441ea006a0b80910934e01995124a0064212800020030e23010280481210c6a8144af0289210225008080180004f044022005810860000e08468311dd449005008c6020140006083032a00240c9115c80d20605990821e075490c20005004ea6210014b621432b00174c400592248ee82a1014b0980c30d3254000b494308c341411142c66831a0812e42028000840220040cd843005423d0a4581010c809262b80523464c0150806000e10004c81040100a4041100086a8048c8055286020000600010300a040400003b402149091033302808a60d703094400d810171791a10925485040402010008400680039222000016084104902100222213080802504b0109b1f0c0205301214d221030000110020154001d9110492a720e508408890000760018008c0382228110459e8c28164040012200040108ea3a2002334184049862d040069800244082014848c94000502788718d06824c281304516857480a0842780f1a211281a3010140824032a0031080204001245c100602044008c4224000f58f9200c2880252f9c0320d08a0119290001964c099958a8502a10058c202c90e1c2c402103002807020240a12a01910040083c2000802205462d24914540023c90800100204e322010080840551221241000500042504000111b0440140082a005020c20100e040100050002e688100210801a040902082402801892610061230a052d8f8000905c108418084014008500cb909aa080f3408180248a8b80405a85703041061110c0110030081501648001603a325b806200144000008f41240c09c0124030000302042203021241828421002004082082200004e424086084bb803845020108c3c404804753871a01844d0a8104011051848401020249400c424000002a208081193082220bd3412b1202100074898288000011004a9a004040e100006cf4bf618aae7902d0c8),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x1041c804040479009801021740d421900408ac609310000e0481260224d0084142204d4400411b001004a834253d142a842600180c0839d98520002e144250991330001d14800000183a08036191012c820c37023110090c040242c801410119280408080a02b0882010700280409c2a01042ca3460008008420040a5101812444640624274949b48420182210526287c4a4b2aa1282904410c5c1020801c9080a500854044204809208020602582560002bd2020e14019203251601080495c0f810d2e82c023c1c148c881943280c10002012019218098295802a8cc04f0058230215450600501c80080a060014a2089b0a800a90002c1f5681152810048520204012609104013498012d400004080a1b9081021000414220c8104150050001023988908062107450044200c0030200031836011882801070411410002328921040209918f2040cf20e220800e18200102044911092204e9290101302200331f64ce222aa44689450404202403080190401ca030404c08822415000b100880510003701550800208050a102203763008143c0c44e81a0242201082514218004105a220c900a0c000a01b046284052c980308872424168411883d0235e040010000402c5c00205152d4029d118e9822842100a885015aa0b260996610801b20760868004935e4400110610104031a5020310000400a260841a608041a30000ca0b362ac1e6800204c02060106370080042232a024c211e0248a10e309046006e302c464434610212c20be63018400d1a808c242af00884a182611671010af262058244b0240b0d230923a49020d0a01206c7ab340200b20d02010220c800200501942449410a52b3c01012d0901c6180204600009d803a080429485601a0c60412620a5048090288c410d8100810c048100280060001f1c04023401048289030940422ca0a200670f50014444a12b2d02d1480086886540065029202240050c500115a00000014141018724200018148004803904d09463180707350fc8040014000229030579bc1061a28011a115411a4813408ccc20a24032278d9050c80702001031141028e0601300c66a0290848b82640408c300841022d60808000b094e3110190004000081512925804a139c809153004203808559162c8019740800300010a0841520ba03249d00484234280850e3c5978c57f4ec8d015ce164),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x1440b00140440c1a4f01b49442c00b3482a8044a28c24842c7012620048000038022624011c082213616c1209210058411d0230244ab9a1100c211405400043a5010200020080c0020071b032422305838e008a6854821021821b2900455000042e381c6502c0020c582622e0f64081c85381584c0308c042650140001c03a248c4008446000400006200128288201390a0000b80a29002960802030420a10c00002200c5028643600cd8215215800210b106540349080b834824842683005149126a02a404ec4a08b808014340000004324a300a03162a002b8a1c047001b609c91e02200609416580169024695008465a0c940089004101400414e012b11000280800007408095b010411251801b080a2020c5161592402202002050182a080635000110a01140806c050240002208a117000130112c0004120463010020214008d2603001128489402200a080218a0340501880610030001cda0001416508122c4c10a1510b20c48400e0c00000006cc20034c3048120a31529092000cc010b28000201182220c404c3a68492711202a0680002402260428010c815000100802c609660280046888429c5880a052110616b12201e845091b800001b209158008000a28c8204420450a10749840df08a10100810008091a22180102a0980d1a48a3042d30cc400030206000119865a1062892c590c82a0400c222c48080040004042887d810c97042851421102098a28000800d44806c00000ec48510bc02246b430442502808d1ca1088b1800a0334831a0080400054098400a103220120000b028024472490b2e1901182221c4020000a684019800248425462824090619600219b04000001838010918268454084191a2408534140002d9d00060043008c05016028c200828022014890a44006032588014202004063102410001a4406400074428822000120501b008144028440005630082a0c05020020220120d43451820228086c00c526410406d4808170000080a000446a403941001404100408014982d3108054b1204b400d341483002203c49c836c007101c28ea002a346029062926100000016140080e08291b9012a02b2449450060b210920960e8084960153046842000d425420d98037130a051802200001842821060200834a004a280e8000284e40208a0a4002300001000311080118922e01c0000405321018860190d40e509c0813783a2320d182001a0531c0e3a10000551004a6c20c20420950b288038e0d072212606c700200180802000204052e10001501442180042cea91206205c410d004248241b436422081c401233200e000009002324071a101218a29100aa0966801a11496c0792c181101400681164c3c46fd594a6afd88f0c8),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x18113c2312860b1098161187c7280c061f4018b40c1b00fa87a104051b100d65680a12dd0256398003c00a780556ea22042c0409580001c5f411000200ddb08ca24002640d368e880104001542106808086a040ac0b0ee50158d88a2a23560200185b20a8210044e29949c70916a91caa8c0090c450000200007891621b0827440ac2d105209e5c5168929e312b2420000180064002154080f450009029202400200a66440900622d102000c2440000424802a34d328342371706c88a4452145010b110801081208451e0010091d02e5361a09930a90ac020848e032140e120220a6084004005b91848d41111101600001040122860090500001c619404088d5810626d0328d1c01883056036860002851007825102000ad586768648471010411055a102229947942d810a51141e0c002a8d0c80000120c44620926141a0d9881a4698a1440e5208012480000b0202398585060081202a20002c56c001404922082014032606882882822400bd384299121440a42d1061b34c0909c740cd48851490329149620b150970c818c021619c48c0ba00004090006180b8841a2c1290584ca300d63154c0a33584636d0053003058616a00058616002310202600602680234b006408150049000109a6082080048c440004b288c0a1d040da0410144400c048404016c008802880692e120002404101b80f00a098400c402020065882e050d1c80670293285b46cd0a84005a12516c009cb0208200243c091c0e446080000014fb0070880800310044061e403b855891858c6240c003b94c450850d4590850c98a6050328c985084d15850851194ee001812318d0c48d50ee013c3011004600080887006f940000008311381c481e12002082069c801b45242d0010a859b16d0a64a073009c58503a08d3002020118010c8280780ec041012000243a4b008a008801b40101090180111404102d8105c28188a6900011189000820832c84000490054081300696200b2030032020462003430d0002b430d060065005b6310d662819546358062990d04a41a2c108e80c300048100002e81891cc342018c0987485468234944a604945089598171c8481966c3045a128114244ca10e5e801220a08a08b032601402082249014001b51a00022a0240803050d0ce2020680000924008253811428cb12c08cd82c14324823111824000009858aa00183c14452840da14f14ca22042d504410404710930b730d5a800204520f00450a00030b60350608c01c58a605b23040d58881014c31c00005048030a24010400003404444415890c4ed0010010832822024381426038908201a84a864c82c3653a05c4804003c51082408400844684051425112889b074762160a65962a00921000011218002045a230048113328020012024a0480051780815420013000c00002126a463ca48b451d3c825045a1a81172086c23448f000020000511848018aa9c4ab44871c94ca39100420a826d0c002035622a288d8d4053b8681a8102b08080b04215400104008b8b658132001229886dd8020004417d1c0000d48101a10222bb5500f2801e000ce35205da4280b5358046c501042f0af806c18168c017c30180a71f0c4340c846830a4621e440c000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x404a20511d1028888401210c85065200404684b348282050009203448d820500d118110824041858201a0058ac1c022d020014406044081202482ac022b08200807c4900180028d880700991f838080b0424180002800415c052590011652850488490100b000109490d4710428084810c4034816401001d2060485009a48d3002140700a30084c4c4808400e81d83000186417008480528888052004ce8088089380824700a8f2040c0887088240802008099102c50a02140292144c0521239e48001534400080c9000014804003220c782083049426900040c0b224280034a118603c1818480282b00409495408840584300528202305c129100420484204112804540c093094e000c002015b703e001c40880840100d5452a0541884e400044000800802a34100011035ce65020500f80c0f10420809142020300704884889d814100081a2402ea82107421006a12040402802e004554c48800244c0020a03e36240841c4228008a28003041d54a146280858002c0010804b1108680268a0000301001e31c63002012148400d28d04c184282a3002480029609a10644400260a40114c517100401c00440f09001184a10d000101776c01084492082090000b8184a200cb85d190811100210214220d04d0082c2420834820541a05002a04845854002100001d212ae0222c9203004404916002203407c8a41048582310a18424a80942014100412c91711000804810f30a422a10810866804064c202048281f6040244a980001021580a5911024189410006c400117801210a090821428a2e0119010188cd0e0108a4284406900201098820110a9064405011120644b8788a408803804100432209200294000825a3414c828206009c803020a0994162d2080014a042482261004100e00881288f0c9130244405011304a8440208d8402004b0110a12884038598840404c403a28a14208482842440f440011b0004148c120444d080d42040000ca91201037c0a1902021930100b30840842a212067840900800447449a4100414021480a9210c284620d09041289f0160220034490110060249a2203aa425c00004200150d10902a00502c1502096082121a0c0590582214204200444084c5d0e9802290c0e800048208249008401b77404000584290c400487811001c010047451944012872001113042c834a00092006280a10c19058a5801094240200731c63c00406000028b200b0844690084001a000d080a3142951c106000a28800a211c10812363e02820019120008919551003a00a01010242b0042170420aba0122c08004140dc889089070460202144808210478180f8050205339d60440004162a008008001100013908c1502a5155804010808811c003e076d40200180039486481815100a441021090210044a41d062020a500610d010881549481006a0a0090c0c16030c4296000a122681810004f2149060820f182260010094000049808001165400093ce24240191424a014202851a044c808820081208870881810278a80712080e4880880b990025008888500908074130c00060dc0b801080919190806280701420065892c8050903025c00401340960518409080a1047158494840004804049089050a5344004d2501d41000a0000c121068080e0fccc807008d8a000c00491f00802086a201aa092024081103011400205a201c1a8d002c020d0c001208440c45805020d89160248005020a096690b1010025305498424010888a045c450229011391b7f0d30552a832c3fb6272),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x38850000389030102128110a4a8540c0130082200085c06308278409c8504098b12000610019364011102058a8010f028060061100c94406720011ad202088a0f7c0920041504a11801000e1c2a601c00910a2070a82108080901410802b810320040a11404e4000040a03a6308a01d002208b010180a278c3101200343526002c410108253344200d0cd80a501715d0a041048000102b11a812600240a44000062b11e4885a000e9422215200806101204424800108104005914158413000b41401100900620084cd40092a0d04544004204021122064105c8308220000b8804402074434278046012003110908084224d8d0100182014002cc069dc25a050102305483a6c10241c05906000022d2100128812868a411270d90108c181091191420018000a2280e150111d102668090a32010c20a40102c04002c200b80a861063202228490aa4c303008a2000010070a8b108d0018018745b020105e41900486040919060820400481c840001c201009681308640089a048018290000033c90198071010e91130015048058c54810829298800412082360428804800209210224c160828894204189312100a08108408b8200681221090300198e226011204328a3006040a880802cd424aa010180028408a055025168015942a145420090602082da12980418040320e002001425a601c200d22c321e8ac0209b200088450d002161c90089082e0001802c4080839a81118e0854e145001000612284080920d61104c1020098bd15126090080830ec068a1844094749040c0a92d0507000040f081c05001e001004123034321102e06a80b430701240230c10840590131802303835101802c16146283da08006490080810e8021012100023a00472201a00800e528009a40913000b0082aca4323116800684046032430044441050982a00ac404027218c8450090540a01500e44acd09a2c0530000d0820d139088821814030040040031d4b0814b002012401c0010002450422a30291035a032c0c410c00170ca30008280215a0c002000802040c01048359c940660004041440292e8208140a4e11041022214a802101510082cc4009d810821005ce129098d2000a208204080d632445560100002006006438e414842202010092413b0a02090c40301430413b4048a0024026124218806041850a100e040020a083449541c832e1049052126a10200440a60018250840ad50105b4444148214240460b00418087000803c3607606d304013424259420018c86030928289c0218226640408040a0040892402042b80804394a4011dc808e601000c8e4881333008c19e31104148202201931204908d9b2048220e1001c00a400480442c210309ec540121501002245670e0054a80204002883122c1389218a9201000c035400461082040174604c58802c804147048a408408024a81400008848766280150e1000268490060047402a524089500400100080e4af84001cc48810101c054004a11925620c0132420297108800069e612483800c002410420f136a98188900444840a912d21623601221129041e206300a048084025885ed000914244229952600055090d904b8010005008446b847100ba4b900210010911041021e0a40082138002895682008180023a04280000233e032070810028c808144642806d1085201d0009a4800838645505042a2053186105808105a140022c058a05c80f133810020004cc0940411524182060057144806a20001610c10080264000741240004af3200d49360100a200042544002a189724050041003d4224280e4808d039400061463228630907820280c580000000000000000000000000),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x800006a12910485061f2b02360410010d60a81420052080c44022804792c0288242010206ae1a02ac0a4b022484080a04c220a6444088a8d9010210d042842010008021441810008b001501024106a8444300811540000208141023684880d08a2010280c2c00401082c00e3001120c60fb20548a240802044083409222a8471c0381088852c4c8083b05010013a6012262102b83420222081c221b114018038104208180842d4027d9a04a608006007b884061ba4e28004108810810206200a08720a412210841010309104a42812b0430c521106840180203816000a25003508082804081031548404012128a3880015100a059040602450d06e1028a44840100258001414900079011460c700404090020026160811112a2282848216210000000a07021320304090208bc708888228222c200a100043414003a020e1b800104802203144b44e65090164040a04008c51008050242d0a00288201a02ee00b13490488500102a8210209000d28083f022020405200c25c308983200404c31080d188040464c41047000a90e4880b3140291882214098042080ac0104409004d002040479010020b2805001a260840642a0201220280df0d121810014a0319270115ac01608385a688800103510402d096001a40c60971000996048c00400ad8d9e001000a2084268c5047102560a4200210c0140000e240a0528c05814a20441388a22120052a4920041824d40a044f000a09187c6022c46ab2d000980408586045082000006c010904d4d2a93a4204555032001088688009141020012401299a08960176c1c20440218000070600310042c88405810c42012104818002040021419498510202217838810090961ad03088900421094119402a05505c0007228c0080e1628504842168179240162304c0003d012a3500240000840004082641160008010c08402ba804881020025a0467c4044b0cc0cc11c98944200054764080c700220c221c00a22024a10800098050180084880101189426880218006c40680411e4400240ca11118938914610130b600060c0220e1a83103500001005600b8144040806c0110011e8b00a8009004ca80040460940200052480c21000c205197cc0c0840890c009081c0806b400408a44053089523ae208220612048512a400c900440044040446060f04e0801b400294c102256802021242010801a200b581400580c20882c08e20081a6000422004220200530ea0001002092241230203068c8024015848a0000030248d08810210f9a006680230319020902212230c3000020026b140000100491b909c089200c201002000e820092a284834800049040408800d10085622840002708089000a00b10b46524802024008200218a0460304c3203812c034029882292fa14803404800247058a021024024480204858204209800c2984001c2000020a022c40e100716500d0803006054550880ad208a01404322b04a49840042000302114c01a0c820508a4a2ea1801020100202e06010a20020704700a45a80400e04042206039e00d4c42805102008110205934c02004244120091a094d60040a0cbc30144008e7910406003a0941ba4428002644c0c0c12400b94006a03a1205830b00010823218088030900215c005094024909808223405c28920700a48c00480c2746540c111006c801802040460401168806840b14c702004803500a401a4aa882008a39190120062001c01810125831880401402000188601680801cc8e0020030805201033204002230000a2466bc1800010c080000180400120010d1604cc060422816d880040810001011088f4408602120e18c0480946924408944414006cf205e08404802948858218400ca44a889e410d5030000c405418487a909018044368010c0a1900064602d11481082201001807808000d00402024847040112c00b290c4128cc7aa00a00220482201120207240000a8060300e412587e91567de9ccc6841957681e4),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x1251408943730d2860100c78000880000010d602840000223203409f09a0539015e681060029104080a781c2263d808c8408900048a0c1b5083002781c000906604a4b0822b0020034420080024101000a458508010e284c4103c55304b24048e2002880808822020009082102a4b0a2e9529c400143009a9100080800802202111508120085880118000202180045408001301494924e4492004017c0c088a8048d096540028611000b4010014440a0009432950015021220100008280040b729043580a201098244028080f9c8045ec8a089246500186208c000200a404480810640e40020041908c2190040004080008201191c48841000030e48010c1048c0020446406c258e9820621188f5000021040e54803808260211126c818aa21c0443d80292018101d618b1084002000804142041b068011200940248c0c400810038204210020a234a16121c03350008ca10220274202144ea8228242b04814a601910442e8d8a0a0c00c24a28105380988a042d3b10609218901087102045420851015c800c08984138e4a010202802106a8280040800e01490a182bd305003c4608851400c0a014460084120000a000840612860402408008618880450880522011f5250a04000b06282c23504a082b0230593a40c04d09000048e2920a4a0d25c0a01d8c000c045605000708132600120023100a100401221201815ca390d180e009004785140100512088a2004a001001804100a432000281001c000820083e08230050964400008058244800104001980a231851000002101041802e1258133081094023754498000008b020020020200e01281b0c309559018221802040c0b441b348a0a208429104588d68250301017090b040908100020164a100010151244e005220700c1ad8bc22002132226100c005a090144135a9184508804d80044100400041e0003085000084000222080d0180044cd468400902020000040581884f002400800b0101801010493828010580022024008c005e05004900140814004900503d00188012022000d0400a0e49040400c04068008012007908c0d0100000202048010b15991000c0580822200010800050860003c1000100411000d90088550c4ad641140482d001804322264200221e8dac1807022500391244404000429340200040848106848f404060520b588d1044a10822828966c11681810200c220c04d5484186c0a40380202002002068800100c91576201484086640d243a00410404200000450c62280cc001040009120d0080001134850062083e080208001c0040a0002612804100c0040029002288824500401458f100480380c584e29d40c024220010042804620024003264087002503510180018dc0281d258292824a3890000485901812e4d06206a082905621a0a30680010285257c002250088510088c3080081201030a43010800280002410803114038180145088311e005065ea0c284140380081000a0ab04200a020406938e410c8818009d404508215102047084048c2483046e5a10288c80e5040a292180182828d8ba11044c032940906a120a20ab9142021720220429880056601c2434296028200421020e00408011818920148024400b06c10214100800200188468c35c040c024a00de1101c22a8c09b24442032080e009538104200005788c423020cb8d21b013010200189041840093860000410891c4c40208000810001004c21884c100200138130408091012802020188230c005312488289bd1009cf8080a01120c8402280d6104a7601000a080004022420540054a6148002811140040168004430a001734858900a888181f401002491382494940640008151000c2020000c4008d080240854442022008008480044ac806140011ca54ba28690a04208480020220880808a0023990126906551e041190a3840085051280040412000802116002006a6086929033048001c0f20060856c18289000488109880de3221c0f28081044a003040b3d404e502c87481602622000010a03584000000c8000f1804030a586761488145248ad9c60b17a4ffc97a3418e6d44),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x2020096054c6c480000a5010dd012100010000324d8004c43cad9404c071480230130043840004bb410421004008280842a82228a1c9041c7c844512494008200941840260310c02a5484410000923e28841c00800091b00e4853004218181a02010a720420206202210a930801804a91a1429068025ca00001800355020675410248c04e04904124e0002908112609441008a400459c820622044748203bb0664300c04a840002000041200514106824680824520ac04980210e051e000b704120441c0220e0008810a9a2000c72c9c10001a0563208681200100a50108232180e201c4d08008c0e1a0000910196148004401b040051288898456110a0a84188212a00860480b0409452580844c00c2092e1014000635802410d0c20404c004040250a5410172d100490da0b86406004a0212110c080ed4800090100411464a690c1200216c1009222159514005070401400004005893051000a30c942148a8090e204120020c48c600622d100924e0501308048881849014e96010201a800900c215080c40fd00020211610020c06162068432206150048925280a823830a84091105101a200088307004480600300805c1304d11c6709c10090251202c300a0006a02624510a44008a80b108108014268a20054041460908000b09e009d20013a8c01602524420005150208d020202424a00859ca04808026406327000018c2203846152020092c28482400729009006199088218a50021807600a60c2140520002088817808c0414000a1689a010431d00c0295a53804082864104210420840225421c81220c880494008a86288480010cb1240205188809c044541200800c324016518211d0852c002500201248ad211003a8211b20000404659c4e18220a20906800c20004024066c24088010124481031090e2500cd140048801ac1090100cc5044401013268010400230015a40b705032206802824d81241c82462600020a8080da0804b0900a8950034004a681f01000e024328808100348618210044421628540c08c448084c31150824c000c96a308a0410901200524d202485100d8803c006020a10807918002ab8c0001403004640908a884813100601400018eaa000c4f108428203001e008d8045092025925002404841028862b49800192085046190809118818150a34211100420c30960040808a61203800407c0b29001600548a8048690082d8080a820003231209c1240d920a00b022605076812d400620010400b264042111051980404841ac008900145980523848460409124040088121b30120100021800b048228220c391cd3101000026c420ae004425a8924000052001a5085c420c534012618018024151101c8088c50201246984000908a30a8801490089822409c21122010821042104130a08100e52d6a01805c610402c8b4280014101880f4088820002501421832803700c200528c20884cc3004804a70012090a1a48020254310e02218c00007063013200809029cd080292120203058820545000211252034018ae40025c803c868000848314101500228b2140084084680a880112845123002b00028061a02452048041c8731c4590641d008060030091007060880022c0450444810a860e20a80a5648900543022610b0234301820041442020005f8118085421804800ad0204034b940490c08890086405031248045a23003189182002410238480a8942149862800450648d001020014010705001454d422248041b420024184b293144100404800095b00818442420290030130e82d8490445a7404152852010100190102185841200d6300014043a482180191080d25148106809030802a4208c102828443510c888a4500106c0110049434c04480002c38188008591c00380c26208405280400240b08263502c00041c9a7180022ca8408800382201c1102410768003c50384200c901a82512080b120b04145002412000200010a90180613306ee020961102230209cd1001288041148324c084a0003924104903901892041533020556000c000029d200b04a142c4a900c00864a8422023020210272840202c0c0c210065093806c48080801c108a3e2480004110952a01846032010c148020801492451109d1c1049c28a220aa1080a0801004310416e900010e1006406200947011014da9e119000d9260000400042405d840528000091b19503480202258a17651dede0cc1edee29ba1468),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x16101614622000a304c0210c4aa8074811c2900031481381c262620000acc2500c800a20642161001f0824010010302c9035a064b0200000501326829074881505000042a58125040c240010c24068a00fac020024c0400941004811681022800e80244a608020400e4c242310020c049800593c60a341265800e8820200088614041f2b126150108019014818022c100390208000010846c1348010e3122142915544491a001a00802b043628822008855c450082400808e305080120220428309e4cc600220844008539803412200007e48280618124694804002042810479100a9a806c84820628849118008401a49e000003b612552140244051021242805569060b7c006700868c00200184094211000b081558c6501a414031328014209030c00cc058850b48120a14003e90a2805c388240040802a028083024088cc39d911420004c61082888040a190100461011333901812cb036420020344080094121c00d01089c019002081845200606a13915890310000c20412020049e0d003001a2008200043055ce48c34200c480500615c92f0f014028804860241820100008344c0805a120050994602880a2088355418400442001c0360018410b444706400004218101a8008c4091012154b0320204c61c4c0a01450601840025411d100a44800119064055901e41889c610c954020808000885c5160186180310409680a8040002810219091542a20ec000311b3469001402451550a008152260113140003944d81098007c0c41084b188401a30800884502c0839331404204110203f00801bb8045c51910e01021188422c9200582502200d8500013ea22810400a200a80640008cc83d84006041204406620013700560428412080031058300203187178801271240810078404a50d025437161210118042200a090541051047600808808090680a08132408182283294038a0903050507410289480b1004020800d206408e184012000e2a2060a80041b0810403502000f10809824c021824b761102e0144020906101206800014003c46010d4183114241000d21010ae00000b594203490c06214a9a08154005902800d88a82b4c242802c8060004402024463a4048b090694000000d802ad010c8001320201409315a41065d0070260802088811018e5400840534010148a600830000088060a5981a500260439110092010802282e44002701001a0480846040040e805139b100140b00801644009d2b18400302824014400010409a0459010b23500143028080020908401886224200008881890819a2400814c090c29113245008d0c800e0010f01c0152112355819040a10003600c00301b548084b1900b09510988a0c410ba4800a0212d02012340082081c14ca220480080404150342108f849919a0004a04a00e0a0d11100c900011880028641c084110800072100900241b4c020c4c888122200e10d2100c914048080a20020a885008400dc50020808858989c52710146100860008c0c21c15a5217ea50100049800192ca4148021a105011aa800280d4190180ee1a245a20820b50102880809500860184d814268102003e48782c088004812120a0a0c84c01d81120a30c610181aa6a0100909a80c80a5d5802a400081420812080a8204881006460c41850012cc81034240102ca458c104000093ea260900090883100a11901001a80c40c5a00c0440012038282046aca00844400a1410080c20084020c20e5d028054a3d1a410098e001812201c148600200105178054040060a0a062030855805ac440e2910011c20f80820c002501c0150bb54845800d0e100aa680401200002802872080904491a0510806131005370134810c8000508a2218c850a4d2e00001200148300120910b201037142000c2824840202124d40700121011a04279421a01244203c00c8448850ec9108007606488610000441702c86000282802a4884498003045212a00b0080400c20000512e02361180240859c01400c954104000a80c4104029c80464000003a81c5204021a0120a54402a288b4082108200004414201a1050880c01420430c51f14810182045e46105024882d42081301180019a00800c800a002819088020d50901400298250c240a0088d04e8089310962000000301028920c47c000a0200886731e31024023cd0d24c01a22024290b000710001c01133288281349022440022871404a445212390a011208018040002042a29304a0229030800e208c10101405441028b00224204932180d8c402008082f00e1d20004cc51208380d8e20800810f0ca88482303d801006194b032402084000030000b52a0c9c0040200c0048c2c80101844810100c161304112e3044508d841280011a40661ca0a040a7088000020a4048422800a0000e201020d8609e48002930076b09090000430e8001804000a6041004a61210202c20a4c203805140500090c2a0e290940010880032805460001168920d44630100206cca100211034061163012080041d90c4501401080080521442522a042270c9020944328000309c94680123141200100470425912008010200211007400a81a8442652524ac3242160c03404a4b2060800002040c8680100d10464c9180000422440202810d8c0692050046b010105843a9100a8405188045c152848160129a3008324069001190401038e0511394001438010a2cc8920804a200140460a80d2a9400828004c802062106d09418022e70861110122414834001389e02602808018a00c18000a2401ac51882c2203060518200040240068d5f663be69680e8fe96982399054e8),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x8814801011940a0fa210001800210122181119200b3ddc000ac8a14056222010a0a20680105040326904405000c0300320414081408a0490b00100082802045a888028a80080102188522dd008a8200204031b2093141300320310e12010070d08ba14030040806085061480301004430803a07b48c608da80dac099841421000206042020800c89406c302c00021022443020b01482000224910801308db2b84be0a62024a06102200426cb700000c222004080062181840106a00011050c82280288181010068a90a4c00520308262884004000360122a2c08f04040d15405491c492014008408ab8030a220804006320930801008100a0c101020802922c202185ac00200040f180a090702120260925750968e030900160d80c012605899c011e4083c8f0260310e740c964032002641714099112000400241c504450d03008800680041c0c01540020819034002c60180200006cca054305b362804c10ca015888006ba00d00454030a0828b1c000f9a437aa085020851004b329d4432024014a900b12261218c220402002009304089a04c1803100460b610b5408804891831082c0c6a984211200842412a006a100141226402022010c0434106088022118460080801402aa031112ac052c1050110ab8c912149148204ab502883cc031008a49280488211a12a90090499100034af84e070b402805b2c108204895d90d581007000994ae1908c020000b804622e12214c82581000808800014043052000926000720c6700000130025005426500108082027110002025880600a414e00a081200003a808c0020c81120222aca2a18520ba11540082c280811ca008228424c0d010000140880e3004600e312208108003084c20021ca0110020c063100c204e12b26b00c407c2442a40424423d84000101214001820c8580190c8003dc580a04014b80183a8c0aa60820610260081000182a20980c00134b0500814104c064d0210010100802019008a5c80084025062040c440270028822920040002d220140c00a100401509001a41224082510d00200f441900801a08cc8007909dbd420600158001068e190a4400512200500000001182c120a10000a20092851d40e012580318a630152400d8306463e400a082034c524146498856120842be000303c09000284c108048802051054001c1c1084a1412840940002024010886a0484101480601c960340010e89027d1b809b264000a80010a0314003c1ac01084c042240001543728042c8e94210281050504a1611508c7e4204190058846c844944442626004050482000410080009254009590fa08008202041828408440002d4910098ec000200200728801208080548016d014119004a040084a308000910504031302a09110128440c9820210dc240010840908040080000786104000000413a0b4290083b0104206292426408014108000350000c581100404180d440c050102005e6080082800e11600098121e378f0090488b8f0010080102859134a10f9d9324a49000402e202008528460239bd00633480404876d102556cc39e200008901072c902b040a802914462810180224921166128340f12e648c882109e0201c15c08604408931c6446100588640044622b01b008e233455c0830108019221209661182034c6c1a989a9022700024319813142084180020100002d0108c8c80006240050810091401a02e120110882086394e814a00135065d90028120445808004c41021a48182402204102291d8113882b894c5850802300604525210c0610a08c8e029113cc0180716c0a8200c480100080608040a3a0100882b41a03410420284000a042821008e0c0940900a8420481740501855a429206264f80e008614a1819352cc141649882210112084044009c509010220ee0822003024000801d016604c00c88ee294208b1ba90001268d0b8242015748032b102984049031423801418a88e405141c590a36011188840583a120227168448905103f0211890088293ca01050004084000a0111b02881ca898c10021087046a2109e463c2080439403b0121001109f0010408080102800020a10445e5814686884019ac40547404148203071a49402317a74030b480050480081048214880a860400480d45480604102ad0c3a80094020fb4205102a0a184ae3098a0928406806258c12d1201102b4069004a81da2184226e220d21d40a180000dd410dac85020c10640906731100d204400804004289a201a01c004c02890824011040094225406008108408e40122844400604044816820854c6c0e00100600013c44024040009000065c0e40012002620230001821d606a034c2664043222073c02b471a170022508029415e109030cc20411000021410460184cc0e58008128011303a2250202b4848002ca91827121419000a000c4d80100881805828522407020090a0c0400030402d8084904708402300414d04210000848480380500044106a2a0892f17907003116120080844130806f080e09810eb8c240a88828e2849128214c202c500001121a420a1200c0118a20008148147802130c0c14200804004002c82080029280a40820005001a86024019232144f1408044514240852340611e5f08078c25064d0216583c11402048050b00708f80110842852020400300029400093202179190914140c2d4242881450803c4c48a8c1c022816b001121410c204bc521610f815034106ac201812007024a03593910060508400108008c80800466a6c8080d6430154281148046302d0d189086304081c489a612004c0400990084001120100244400100346e82b04b4e3d88982010c458694000380112810000265002424422b3c7b5204128090220c9161405200031088020151d1d494e220043250981828d8f44802308a08092c906610494105350555c086400310d010001a0000411200c0cb02a8035c056c240410038c0803f405515d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x11204200808211502288180400252100a10606100a40108001002188300c044620181435220205ce890c5052228905d408168060700a5204280112c0008481a020000e0008e086526a0c0006221812115417c2e508a0c83464321208108acdc153010ca34044a01100102034100088c4630040505500044200560083104e30006011000006a411400202100082808711202a200a008180088801cb500920584c98d118abc022a088521230001109008122083c10441d48401000000c0bcb801cc878401c128630298004818331418a06c9906430846276a9a08000880a342284a428000480108814c88c000001818160700302204900240400140090200781808a00084c5000010014a620c1581c80000070004c103000a00002496041408c0010961020300402200102110a010056060610001b9001392018c0090344040060141241088003366e8001243220470241c92509642c05000e56298aa299800c22104908c07068984480840e89860081000c10100100154284026095822018a2a018c4a05202948c2e88a195e13d00220f414100d7004a002d680c91030000100100306251200413010c000932ada3320a7143050400524214032068d030760405d400040f6110542431556d2823222182c312429100000000410a000e0109a00444240c241c3413bc58a88400702806073454088014021810204104aa001a40024220100241182162e083990006c631b00be2852020038049ca440a82000004000004e91042375001032804050a1b60112ca3411c1d28a041c00c801602800110080208a018412007a06490c11285882d101c01341c681c48001c0000c8a010b000a00c0010040e2b1824282802b4428c20000c8000000013680400800415a410088509608009060214404008c800030721402900a0102100008349201434d05bd30820880618e094329000c8540102000a00605a3d11001828afd71634f000215844d21907039110b905a7020a01c091145a20aa426469a21a04202204c844459b8009004801510905005888812204800020260c8061e801200061b6b4b00182e041bcd22104cd2010320887039033b20207214a5aa28008412a2006d50050a20cb628f2c006cdf80415c62000103289f64006c20c0801300104010319002024900203060288054834000080082c0008068000140258386622c2cd0c5818524a18446420406518112381cd3094341881107c2440b602cc006800a983054a815023052041bc32980593a24080d88060806d4cc888a288620174782424200101bf48e53880f88aaa66022002c00100850091481624104013a40408020a20000090088c060a400401c335e51883143b42912a42621240814010e805621440a415bd68c00124c208b10241500140802000841426004c4083232000044a2090050024803020400118040c088120106d11821000020428820c000010e284a5281a2c50137aa122158d0800423ca4c010114440000440064a1040300010000015800041054110c2e20919008281e6212a004c04148000000a15002200001a3cf44408082682343980084a804e89320c0f9006690b801ca184105a8045d08a210118084007400021430220045a0091082020844802d100220614200017001080c40422885d100ad0410c29c00e84b3004f8182648b900a90800ce1620b2080811179e2c000022005428000000941019002a4233c0a0804c4823a1844150410000d40000040006010429300110000111440401929e21000858d42242af64051a2c0a5290a384000018208a1020000420c45b0402408818100c4001020600920050048229100002626081190032141080020081400541204688219240018b5ed412811423500b840140812423212a44a16e14608c53d661c0100128301888048000022820081012e40104123409448050804001a00220332aa88f808e53897ec0400212120f17402308a28889995b0083008d808122e4d00ca61ec10250620540a95060ca800b0019a03681121f04408c16148659c0e2440c53010213110c29250c0d1859a1a2330e0d20140000b008001a0800800016095008a0306020049202004c604010400640081821b00137c8a604000231d4100fd9b001a78a369822850055b0022a410800a2ad2942702026e604e07088260402599042259ec103a0c00696b6c30002400bc3009832020000902240888d005048454009004800ecd11109902202102c22cb13212a822d144481c0282072d04e8444e0704c25910d420007963475fa8a0c00445e2d03002800204015098004a614838c3008820865ed0596140249608000420402804a0142706000098801011420304800834850880412d4100080100b640000000098000218a116a00a0a120c6a381004001802800684028980001c00091c0b1c16401c045a08d0a441849302f002410c02882008044000a034009801c1028a5c1c41629a44036c2850100a6040057621044b90000010000020a81129c900e0020250a3e806c631b0004ce083a3420c412004022120012c002a904102040c20140088151670300a0700108a8d1ee4161c121812111002c840380028410000000044a12461a0c222620a5b55461215044378100015d0103706058b02601421250010506147282662daa64800184064100245230600400400006044980b5a002900758041417822005e43d4c288ba1894a02502918c02a28c0220d4832010a154004004041800408030c8b81080910c8b0701884904221800cca2a8ca353800501a13485249c120710226124000bb36600088412414030010116048018c024e4004ec000430303500402844204002201006020434840018814103492000028006041900070000009c0d41823294004000051908002880c0f0020480140010120049022060070340c0c0000018899408840090000a1290a2162808800082cab72310861304c9b028c14660c09000ca0630a41c010f099c00e9e81800000401095c11041e082240804844000624250882a201ea8c458c990d02480569c0088800c08028022a02447080a080042020014412b000004403000639046080350021100055050100631188800416020400440291016298406541d9a884082426131609828853a1f41544240c223000182b253083880038000202c0908001a4400a102528070300b40815d048a225051848b9d0202256140c023110180608c20040008401280430304280425200100c08a205442080802102440000000000000000000000000000000000),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x1583884980610482040000b4022020000792a00180819508900607421cb828b1680081610000389080184d1b646412a02f20214801010990200811100c14c041009223340a0438540d2808000331080048804610e001c0010030050c25000004411408aa868604a8135000600543208089101587068800006020907c7a480206a020c5580404443008840700100044040940800f124900d08a011ec40020390e28590ca12008010d4d9000500cb80e990108c2601912204208000080a4810a0d7066a34020440048a0004a069d3c0018800c11101a54530031848810845443000000108c421089011b040408a8818f920a0586145a206101e00064700c5014800904851ad2006140a4402308225a0118412020009c0240958148020d0321c850c09ec122680040c0964268e521202004a88d04636410004700248000108004889b0c911080ba034568d864009310002321410400049903aa10580044c4c8a2000445a550314798881c802180803a280ea4250218ba21400080740c40884111822c85801d1e328689050004a884121040884221a0480a604011020420242505040e184586b490004440102480108c408401201218a982849c0008120a24044a18d090968200f860232431d481022830018482409c08685901018840c04400804770008044a409040c004010700ac8400a450501430402025328080043052000115401b278180040084512600e05300610c044004010ec00102149085063c0440119b180e1111210c10052aa40056524c380080191824f04c40937044000123020022944091ca70b80081010e0000100102102685a2200400d6c101001422441004820600481480e004222a023044340008c88000140441008324300024896300d2122070044800401d598448082016400103810780004601380682a4480148865c211210a988a0c0890080002db1085c0407b14e0763040018008002494041009950011900d438419000241011501400aa068038800012228d242290050300a20e20e0414949200760037160000d118b4211205288008030800b020910402000010201139ca64840c124801504064102260402011e010c0000e48800000b522b289c092228d5010000400090825ac0400103703813322080118411414122019658400c524e150741232000408308200280024082010450e830280850a1ab84124a021cc3040604613080490128c011448529011480000084a0c112e0801884100050000c80158d04100a742a6854004a6e0001482192208324404c10290828921620888400e0000210418558024c6680881908211101000180b84000883082410043d2409848a12204d0224544e10420a10210a81326904020a024000027208912020642137062040102e000b358822d200403016d1e6a000a822428ab04060016a298ec10152502010024ac11e2029aa02002488084b098c4600c70200d43a20a509082219624031a1a80c481b382082008440604580004ba102505b915200010020a241018008042000008150884521826200905085280b82b401849600c228100381a2091820800000080026714004e081c4400b1200a25004010c09280805400063902061028085008c80c0c06012ad690110048845c704588822c00560000300202484847300450600120428b2001059020c000a954011c84a3062a601d92015064150104001a9124406000804001e8c0490070914c1400010c310562215584581c600501050202042a2825c01612c3107b921ac045b0c2d5441c088140112121803c000054020d89cd270100201290201d607021300140162124802c202a420802a87ac4416a80903082340900700001439a80740002504003140080d301a01008119428100459908031330300800002411001e010aa082ca0044212080028800d207285d00410800064c060282218041c4402017803200032002216088d010243202a0b15109104a412018a5c23060020901208960210048500012a2b071004031484108556c18c6b01c081c28000044c8a018006b195034810c340e000502d5488081a638024070402980030106085002a108008418a248020803784b00cc20704460d08c597a1002109000288431909a90c542c01202100083010120080030691c4700510920d21008281805b40244ca20f6124a00a1106810a8012007244220c12084508424018042400538c80a1048da912098028181520c84844520461487503158088871004146240258180c322cb420c11902250024e02a0d84004206047448580420390423a445480044047610e012020580821ac01006091010262049140019110e518101082a000c0c4a4be12340a4d0830100ce2880443841225174004846212010011a241604888a80121e18600001011400610403091008015a10350104580341e01e7848e261228000ca9800080202430c00612200144019301c0304450c032f8968944102a0240004120431a7c0e524032d1848942e8b140070121001708242343c00816400695024140019e084820069ba0851384220002c230044c00a81108600502b028368007184042a4814040081018640211a070000840804249b111cc8291a2280005428114234823d8b07200820075800100d22040671292694b03800a2888884601d0084209d0a014300a10a34509800924ae81a040909c8481010080301528964604649000820031004128050140000141381312670201812100948200948c81f30462700024b009244180109a440490a0001012a862a09b404cd25001511ce8c00530040c080a841c000280243402204048c121058208d0409404010001850c560225a801618f00000202601001020031d12000a8c380443601051024e2d62385600040818180082441440040064440b000a5f080a15402028ea03104089080329000208308200000c01072d101a08a1002440118d0b000403e004200c4d0006802061245521550a326010011ac000082011da0204650f4019200010c040a0400414011908a007a00a22111626445300b2101465d20c4642880400c810430008882000b10ca1489988081422021020014108400bd208f1bd2028e0030441888040103e140000a80240a064114809310054082000a815c0888da241a04b29808011a22c21408810329280c0820c0012506010283202432745d00301421449805900089510428450196300d00082e89040dc820020a030a79d000510108d11b18848605b9001096094020508001048e2139858804a887a008026e41c267d000000900804088800d280189841030aa400410010850080d04122c854005110418d9d2220504440f003404c38841d010030ab7730c190a4be0af82daf67cf3112af2),
      (149,59,4,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x51000a04111013000e01444258116225c00490938021a025f8e6010a284030846101042915984aaa040162b00052e84611a02040240d4008113008206a410b4003002922a814050110107404a60002a04030124132bcc0020000080400001a3280260041d00c2e90244000a04004b688060520044100444f50010522049184800001e0043250803c18c88de40088a0198602106420800408018892421180040248d8512100c5806508383190400019081440658a21aa4a183300320003105c44004e430aa082228c9764486902505154384c8100c394ac05040734302008450958a481a25311ca002900007490144c8016000e44262000190451818b240a2501b89d16240412140188083081c4416088e9681f0700c30000003da080804820701c4100b0883c10101495006c040830212d42008289000402130824062006c56a7494980418003020c0289085811a081840c28510880882000064a20a4858024440500300c4c1c011001850151502dd000000280100250455015361a001a281948694714203089004090070840901a09c0099201082a084a002802b149920087011018c4884b018d00cf808001100801a93101001204c04100dc82d06022010100c414a5204046401804d0008020c14684281084882d8060040802662310000902228301c100011512640cd18950c091528404d0c0321650f002c0022080164020109405804180088802003042a30e021021069201448140528220004892421004104024000a6101080680292b920804402429111200441680c3a56021000850011a311764500aa8800005a8014e8149062c020181014806100684110a0200602c894044a82082a10790d0c20460ad238c01109300209162045a018900281c083908c152040200204050008002ca000a40380082080184102b004392318846841b81820404004019172008103841101006e041840270091060081c3864a2090905604b60002005400820ca181120040c008a31f0888000823470a434020060310056718801e7002f401a507a8414848826884020229468801d14a4a51b012a0103000010004010b41014800614749881b4ce836168151130880080802040c84c2001b288a1478363822003000201a04d8a25a101002a010007821442014208d4006403498084c5560000a508c600208104089018010290280013404cb80402c00e11012100d08182014083ae10328349853e000004b41004041ca4000ac070900a8230803524408422100802c490080804a026367060e870200499800411231818611400611a44a29572100085598004e81884288c0a0c050902d2840e84628060c88419581203254d16c00200000502a0040030a216c804820824001110a05040151002024848240900ae05075a00103461216b8137081048c18048204e228200001102212374c924922602814386e100f8041003108540d2362211eb81400c002463014e8e4cd7159213004000122100038845154c218017c3841414c82300040a791210824d006114a4180002363b00040be2010c051123889037c0191400080a82502500c60850020282001c470140381802100821568886002abe996c304140484c20c80800080c83e9000242101250802060082000113a22100002900800464d0550428b9052541022580c84125c81a820c0e2a05064200821982a290008994818901a904c30d8a01683490400030020424845690308050680a004440840040da40003092205c07c0880a086000810550cd242110004048411840404000098942429590234900408045bc6011400726d20222a400f08d080214110301718466001c83b41598000acc0a04a0081b00806cb64000516844260e9104069012048314a4004104c033820008300a080428711510c206c00504463552114204311a2c46102144255631105001b0218454470a10082806080020e601904100129460902404b01044b832110b450001369b00806c0802902819a8000cd416e09c003310c740604414200858878012a22025b2700144031ed1008100496204d4a12148c8000101010c4109010004421259855040800308280881f01d02248600012d810010811100280b05008604b51092102006000104960b4028d861904ac048c094c88004a2a0cc20802130502a381820ac09d2410980d2204152504e8a105505931000804a00004222e440002080302008524042120004be098080008098219090141061b4cbeaa003088b5420804200c0e0140711c0020a02005083180520520a80800144c01f60488e24450184023e810006e3620000c12944300592084244f2810006209941410e1f400c219545108e00042240001006424d4759938b940631200180140ebc42236258150846004100f8043b0e140a0322492499762422044000020a239020900c18904087640eb42431604002d70503a8048120909202004540105028444001208209009b42286001002a05000002001b4595260240d4c10898300a310b810a5a048501828188a108c0b9000cd5080042754a2912c430014430c0c62441000cc9002070b83073632029008080491a008042210811256008620a8048701a800129c101004169000003e50c960a6043ae0814020c085804240443801a0100e990164000a04a0400c048810408200318852800035519080c960130015882140211420f000402a004042d228d902c02000600220e360f14288a6c00219098102008080088644540b4360b996c08c9714300094041684010004000060402a406c5292945c008b14a2020108b208909410af052c017a0073c008c7350046030020161287162080008887c62880181002440c2982080150020003690350484822930e1c08030448072010c103b00404410e040802744c0100101020c0ec10b108c624e1006a0410c00820800e01280029a000800501020020102541884e081c0a0048c02d102344820064844018e25a8310218584f042a0820a9101489a030020284410b00430094040c0201a304940b9400ad000008aa8051374462c40050800420352e180b4110024444a1201100824ea4a00b008404328001201041004212489000220a50140914024b04204203862a1060020088800c100d0148402013400822001a00785342601859010a544818548c598132454400041c060a22048000462332008100300da0890840a10b14182008005900c01310102529411804040220305a09d80410190240040464ac00804400080f98058c06908918c0440708024c946a00a0029082a084024c801c82c0481087004810048860214714b094c0a2c002c3654055105200400a0000005da05454050c004401c1918060050111200d0928229300002088088450a1810c082c40d0848a018206000c100c94972b51b0023012086420100048a080215a420608101b00549404041e088680411c070209008082de0000006180707c0b4b88834111c0860808c014241012345c8ec052281268c0c5104c00023211380034009914049700004a0029c46522c0928d4851080206167010501a94e18040990e154505204b09137498a22082a8613900111d0460002600660c292ac228d30114084c000104c60e085300d18042450d89201000c4212488c00810008213042030cc02888013d8898c1e0085261003c0000090c49022504005791100411002503008b690010280011204ba1805c1003200a62c00001008000020019ea64124060102a00032901704044050140aa24a00600168412b0208064408015812010202c4310ba50006a340102aa90cd44a1040431086010a2840338fd202c200e4849001d223440d2111403800640444102800450000000000000000000000000000000000000000)]
    apply PowerfulCofactorCharts.singleton_grid (-83265) 9248 1150 27600 256 classes (32,47) 574 568 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83777Form16

namespace FusedCofactor83777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 760597040) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83777^2) : False := by
  apply PowerfulCofactorCharts.exclude 83777 760597040 290 [(-83265,9248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83777Form16.verified
end FusedCofactor83777

namespace FusedCofactor83833Form112
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 760258286 (-58745) 59808 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 760258286 1150 27600 (-58745) 59808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-58745) 59808 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-58745) 59808 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83833Form112

namespace FusedCofactor83833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 760258286) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83833^2) : False := by
  apply PowerfulCofactorCharts.exclude 83833 760258286 290 [(-58745,59808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83833Form112.verified
end FusedCofactor83833

namespace FusedCofactor83857Form119
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 760113221 (-55535) 62832 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 760113221 1150 27600 (-55535) 62832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-55535) 62832 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x410220b0f1001000114963a188208444010580052c8008104c44300c08842241870011021008a40079050c0b2c40d72000001404c04a0084da0058504629d008000110aa12084780980188aa106a4014101202b00210848c00a4c810349141801088011a6c05320d4042c80a04040620814c8200920030021810641640104002b4b088c2448488a20100006ca010008b0005a882ca44040410241088022380062c02134c428080902984c22401000707a900070a60020b400c001e280001483414192084004850098190a8b00800041640120019940050003886a8025909282204068b08a0180d104424625801a0063430c62810850685050015c00281c640806108881018084098a09021026444060d88aa3040122991010400e18044ee030016802f454109013504405010811010001810f0662614a2004418a296104879600580210180437114001014424006c050c0030278800290660420a8681a8502204001700d0030604010095338008813009090941281002c02a06c0501629401051083882210101051848f0106810140d10c1181a008ac4060344265820144204040212a901253a4000044cd05d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-55535) 62832 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83857Form119

namespace FusedCofactor83857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 760113221) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83857^2) : False := by
  apply PowerfulCofactorCharts.exclude 83857 760113221 290 [(-55535,62832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83857Form119.verified
end FusedCofactor83857

namespace FusedCofactor83873Form172
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 760016550 (-24705) 80152 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 760016550 1150 27600 (-24705) 80152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-24705) 80152 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x14080001f48714ec065914008148101052400f348b21974542420432206e111440429ce68940c300c8041701013540ca342818a1802804091a014148108256780cce070084000b04a08333022800008c0e046b04604107209e010051121a00a284620060148110500930330851c0d70131c1080761a72161114090b80e74053274000942002026b94405a22078062d2045600f47a110d4c58e200478d851412209448801158436190000220000518a00d142a1b8101a8d120c10308f468c5a04c2b08b50b6b0001443609925a58102b63c003e1260085908200038484242250202040d23001042024c04121298909900009a00813081c0868400102a0d0182b44701307644a229080cd200a8442c081414025040819008aa028008018860029c3d0440200050260511ac2868100ae40064448408830562012200448a02421180912224001404c94a01199432c3163480868b8448434002b601600041280158b01366630809a1b83a18842100a800300e582ca1048193813510040828650c20294a00838c192292e4c300430090081003101873050800020142411c821218a82202a04823bc10401204300d68000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-24705) 80152 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83873Form172

namespace FusedCofactor83873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 760016550) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83873^2) : False := by
  apply PowerfulCofactorCharts.exclude 83873 760016550 290 [(-24705,80152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83873Form172.verified
end FusedCofactor83873

namespace FusedCofactor83921Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 759726719 (-83121) 11560 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 759726719 1150 27600 (-83121) 11560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-83121) 11560 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-83121) 11560 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83921Form20

namespace FusedCofactor83921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 759726719) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83921^2) : False := by
  apply PowerfulCofactorCharts.exclude 83921 759726719 290 [(-83121,11560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83921Form20.verified
end FusedCofactor83921

namespace FusedCofactor83929Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 759678441 (-78521) 29640 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 759678441 1150 27600 (-78521) 29640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-78521) 29640 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-78521) 29640 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83929Form52

namespace FusedCofactor83929Form180
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 759678441 (-19129) 81720 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 759678441 1150 27600 (-19129) 81720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19129) 81720 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19129) 81720 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83929Form180

namespace FusedCofactor83929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 759678441) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83929^2) : False := by
  apply PowerfulCofactorCharts.exclude 83929 759678441 290 [(-78521,29640),(-19129,81720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor83929Form52.verified
  · exact FusedCofactor83929Form180.verified
end FusedCofactor83929

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table83713 : choices 10464 32 [83737,83761,83777,83833,83857,83873,83921,83929] #[7,3,101,0,3,61,0,3,0,5,3,47,11,3,5,0,3,191,0,3,0,7,3,11,5,3,0,0,3,5,37,3] := by unfold choices; decide +kernel
theorem exclude83713to83969 {b k x y : ℕ} (lo : 83713≤k) (hi : k<83969) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table83713 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor83737.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83737^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤760839240^3*83737^2).trans z)) limit
  · apply FusedCofactor83761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤760693898^3*83761^2).trans z)) limit
  · apply FusedCofactor83777.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83777^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤760597041^3*83777^2).trans z)) limit
  · apply FusedCofactor83833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤760258287^3*83833^2).trans z)) limit
  · apply FusedCofactor83857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤760113222^3*83857^2).trans z)) limit
  · apply FusedCofactor83873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤760016551^3*83873^2).trans z)) limit
  · apply FusedCofactor83921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤759726720^3*83921^2).trans z)) limit
  · apply FusedCofactor83929.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83929^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤759678442^3*83929^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor83969Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 759437165 (-80769) 22960 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 759437165 1150 27600 (-80769) 22960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-80769) 22960 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-80769) 22960 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor83969Form40

namespace FusedCofactor83969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 759437165) (cop : x.Coprime y) (eq : x^4+y^4=b^3*83969^2) : False := by
  apply PowerfulCofactorCharts.exclude 83969 759437165 290 [(-80769,22960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor83969Form40.verified
end FusedCofactor83969

namespace FusedCofactor84017Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 759147887 (-30225) 78392 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 759147887 1150 27600 (-30225) 78392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30225) 78392 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xc7068001a0a3409880c8a048861161002c204b410940202891e60711012a1006186500542038131620042070021635388684000012a9508610869780054000a051c8c20b0091d2001c68c8848b4202100112c08d2442c200802b04204585130104d3500238640142c20891143402c482449208004cd008620640471828c81082f20401340d13003080289b050010561ac24108168a081c9011480335008d04029305668240102041c2100c2088111a2acd800e07a06000302217300032c51038692104004901cc4c820488184c04c040268166031202240108800fb9801134b14b8090008084a0804e2928468302344e2020420910384221b2801140c029c4303081031b180e260020404300c041c067808084d8686110a06a001440862b42c0994440522680082b1320008855106ca1812050245019b04c4610a00805f0500a1580108011142518a4080a80680a285a405c07b0149020540084260140a140981d102720001224e418802e414d08604250124246a004a0a09a02400a4076902609460022982510244324c07410264241e008487040880a218e080d440022c588158b4000250d45548202045d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30225) 78392 1150 27600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84017Form164

namespace FusedCofactor84017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 759147887) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84017^2) : False := by
  apply PowerfulCofactorCharts.exclude 84017 759147887 290 [(-30225,78392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84017Form164.verified
end FusedCofactor84017

namespace FusedCofactor84089Form92
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 758714485 (-67161) 50600 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 758714485 1148 27552 (-67161) 50600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-67161) 50600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-67161) 50600 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84089Form92

namespace FusedCofactor84089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 758714485) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84089^2) : False := by
  apply PowerfulCofactorCharts.exclude 84089 758714485 290 [(-67161,50600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84089Form92.verified
end FusedCofactor84089

namespace FusedCofactor84121Form189
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 758522061 (-12679) 83160 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 758522061 1148 27552 (-12679) 83160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-12679) 83160 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-12679) 83160 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84121Form189

namespace FusedCofactor84121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 758522061) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84121^2) : False := by
  apply PowerfulCofactorCharts.exclude 84121 758522061 291 [(-12679,83160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84121Form189.verified
end FusedCofactor84121

namespace FusedCofactor84137Form59
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 758425894 (-77175) 33512 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 758425894 1148 27552 (-77175) 33512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-77175) 33512 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-77175) 33512 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84137Form59

namespace FusedCofactor84137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 758425894) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84137^2) : False := by
  apply PowerfulCofactorCharts.exclude 84137 758425894 291 [(-77175,33512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84137Form59.verified
end FusedCofactor84137

namespace FusedCofactor84169Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 758233653 (-81719) 20160 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 758233653 1148 27552 (-81719) 20160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81719) 20160 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x8229b10ba3031808002000141000c0202b0e008b68c080481808022444732d0620804400110a000110081012a38f1906004a4c861bb34e1d66600000008254100e8a5c2d008a90091d4e68018e0a8326e02bcb01526495904426dc140a0000009004200222080204c108001115005e1b4800408c00a03cb8e41a0085a0458072cc0f4064e12aa001010048112000800064012000a10090302004004040003084405a1032986863050000208004108004a01000c100003280de29c4c06c4418af41000900138003c94c15228804000d0140086a02a65aa16d0ce8c024020448000144a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x8080204824915380000402240019008a040847040348880420b021063a01900f010602588808000014814080040b00050000002002d02b002000008002002ac192840880a80090008800100888002800022000c7202487000a004a80302cac021081180853701012201447800890a49010882203808841102690000620040090801880400002180001cd4684510202020240021801055ec00090200000000619129c01004898411100004c00804400410108082090000238308840002c84a0806002008042008002c02818608ae20c4800000002022110109000000121200004400601800800c0300110000242400000048404422020000000091833a8830c0a01a0000021008020030086909a000108860e0000048208084041001100801900004c410c8900401ca40c3000000002048201bd50400c2001202020204510b15940000c200001008c0084801002300024b204410880e02208840492848800f1140224040765080c4084201a9a0600a900280070920261800220000a0008880400088004800e808810a4c1aa000000800002006a05a0020000005000681000814094000048088d2030407804c02e30420682100889601071081028004c001220100004e544920902008088ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0x101c40099171905c80a25400050454002024002480024190282100424663916c814800108009434a320011c20b9022c30105502000810202e5880440101040106141491c12a0d938420102900516380780c419920020940020602c0522900d00e0200044200440a324102010408571554a2120200e4440b9ca14000d110e04e508400ac24da44008143f423131823001704290122000a0189151c265a0508800e2002440400584080da61679220405800db009608c204561406205b2602014d16801868dd10a06520290550f30052451c08256030d0b80801ae00901240a2004056006208030040c440241040958133010ca70a068040000a710204010cc010015908200014802024c2102404395d40b1282428080c5c180042120800020218a6831856988051300c809a4381299b80643527c4001010a00048c462800202424e9111190159300c402a88325420169890434064001810203840001405040a80805c02031400010c4042a0800441202003482200138c004a00091c000006002630095820a5e053039000a881a14030000a8801618d1420444902158048804440010813a020922102210a0030082c0018a058008202010084a20a884008f04712222401190e622305640068178900809490d33a0830590400082c098228020c0a06080000442700d27010c29a2021a83088b008280103f788008c1060a002184250461a0054a184d810080000133242442002687247912050350586a20030b52a2108000002c00e980e04a63d7e45d81439ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81719) 20160 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84169Form35

namespace FusedCofactor84169Form163
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 758233653 (-31031) 78240 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 758233653 1148 27552 (-31031) 78240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31031) 78240 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1001042005aa85dc0030180468205430860800114b0dd120084246a607269a104411a4411940902000039434111454193800c2832040004e8602111190826000d8c90c9481040101448430842400026020a03300c03242631680800146804407001044c047888000231208c01d84474081463e0420c621807012507a08a4041020341000cd0932954100b08a10104f141a60034a019918469c10426a7081410282914e282c001003002200802216450042449808158aa0522408153b5320c800d4a52910806001be4d002129800927e060241a3e04004063105028081100014109081aa02044340002450a0083b00020204008e1043050022840032203c0a0943482912201b00fc0443288018401a0c014120810c32804010021083022411240001a412108124048070c284a38501601a008102006494302008001a00ca0118028140065209058813901101ac14a381002175c0a002284221ac000066004bb401306320b03003024da454008801a04c0482483a040a08cb030560400001a2a402a28428d224214440000448b1090c02270009408a02008600844cd00040a2e2108988a20140981080e028440000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31031) 78240 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84169Form163

namespace FusedCofactor84169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 758233653) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84169^2) : False := by
  apply PowerfulCofactorCharts.exclude 84169 758233653 291 [(-81719,20160),(-31031,78240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor84169Form35.verified
  · exact FusedCofactor84169Form163.verified
end FusedCofactor84169

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table83969 : choices 10496 32 [83969,84017,84089,84121,84137,84169] #[0,79,3,7,167,3,0,5,3,31,7,3,5,11,3,0,13,3,19,0,3,0,5,3,7,0,3,5,59,3,107,7] := by unfold choices; decide +kernel
theorem exclude83969to84225 {b k x y : ℕ} (lo : 83969≤k) (hi : k<84225) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table83969 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor83969.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (83969^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤759437166^3*83969^2).trans z)) limit
  · apply FusedCofactor84017.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84017^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤759147888^3*84017^2).trans z)) limit
  · apply FusedCofactor84089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤758714486^3*84089^2).trans z)) limit
  · apply FusedCofactor84121.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84121^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤758522062^3*84121^2).trans z)) limit
  · apply FusedCofactor84137.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84137^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤758425895^3*84137^2).trans z)) limit
  · apply FusedCofactor84169.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84169^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤758233654^3*84169^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor84313Form37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 757370071 (-81575) 21312 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 757370071 1148 27552 (-81575) 21312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81575) 21312 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81575) 21312 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84313Form37

namespace FusedCofactor84313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 757370071) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84313^2) : False := by
  apply PowerfulCofactorCharts.exclude 84313 757370071 291 [(-81575,21312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84313Form37.verified
end FusedCofactor84313

namespace FusedCofactor84377Form61
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756987046 (-76935) 34648 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 756987046 1148 27552 (-76935) 34648 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-76935) 34648 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x408082554561480005a35023468800456020e308a022041c24200f0484c8105c064984481148328800c520c812dc04a00480b20a0a400ac4849014840c216504e802304e48900009c8117032050a0500c84200540812501bc07404b428a02c02a0204a3148511002100350a0141f40200a10c4641b3014481409030a6c115422000991a82002c8940445320685a8c2045000ac0a110c2c36420203cc0704060184040800c8e031b1810218184728060510029b0884381120840808e4588182c42928e4020a4202001203a51a5910033be002210048809180cd02c80406406430224082646701240041092c381146980019d08818000c0bc0e00366a8b11022086010870408100482cd41928041620159802510127020a2d0210486b0d4100141b22802180191605900409e8210262831c404c08c20166400209244824680585112208685004c3880159641019143440841a8020086844962069100108085a242262c7000971201a08627140a00054003d2c210c2152a90000042c23958d0801c084008d190380854014c30c010a90111c0cf122808052105a40868010d10c2240a260232058a0b0002c1c6022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-76935) 34648 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84377Form61

namespace FusedCofactor84377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756987046) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84377^2) : False := by
  apply PowerfulCofactorCharts.exclude 84377 756987046 291 [(-76935,34648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84377Form61.verified
end FusedCofactor84377

namespace FusedCofactor84401Form185
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756843536 (-15951) 82880 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 756843536 1148 27552 (-15951) 82880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-15951) 82880 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-15951) 82880 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84401Form185

namespace FusedCofactor84401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756843536) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84401^2) : False := by
  apply PowerfulCofactorCharts.exclude 84401 756843536 291 [(-15951,82880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84401Form185.verified
end FusedCofactor84401

namespace FusedCofactor84449Form175
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756556720 (-23199) 81200 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 756556720 1148 27552 (-23199) 81200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23199) 81200 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23199) 81200 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84449Form175

namespace FusedCofactor84449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756556720) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84449^2) : False := by
  apply PowerfulCofactorCharts.exclude 84449 756556720 291 [(-23199,81200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84449Form175.verified
end FusedCofactor84449

namespace FusedCofactor84457Form91
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756508944 (-67895) 50232 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 756508944 1148 27552 (-67895) 50232 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-67895) 50232 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-67895) 50232 1148 27552 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84457Form91

namespace FusedCofactor84457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756508944) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84457^2) : False := by
  apply PowerfulCofactorCharts.exclude 84457 756508944 291 [(-67895,50232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84457Form91.verified
end FusedCofactor84457

namespace FusedCofactor84473Form88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756413414 (-68985) 48752 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 756413414 1146 27504 (-68985) 48752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-68985) 48752 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-68985) 48752 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84473Form88

namespace FusedCofactor84473Form203
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756413414 (-2055) 84448 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 756413414 1146 27504 (-2055) 84448 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2055) 84448 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2055) 84448 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84473Form203

namespace FusedCofactor84473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756413414) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84473^2) : False := by
  apply PowerfulCofactorCharts.exclude 84473 756413414 291 [(-68985,48752),(-2055,84448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor84473Form88.verified
  · exact FusedCofactor84473Form203.verified
end FusedCofactor84473

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table84225 : choices 10528 32 [84313,84377,84401,84449,84457,84473] #[3,131,61,3,109,5,3,271,31,3,5,0,3,7,11,3,67,29,3,0,5,3,0,13,3,5,23,3,0,0,3,0] := by unfold choices; decide +kernel
theorem exclude84225to84481 {b k x y : ℕ} (lo : 84225≤k) (hi : k<84481) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table84225 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor84313.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84313^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤757370072^3*84313^2).trans z)) limit
  · apply FusedCofactor84377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756987047^3*84377^2).trans z)) limit
  · apply FusedCofactor84401.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84401^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756843537^3*84401^2).trans z)) limit
  · apply FusedCofactor84449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756556721^3*84449^2).trans z)) limit
  · apply FusedCofactor84457.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84457^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756508945^3*84457^2).trans z)) limit
  · apply FusedCofactor84473.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84473^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756413415^3*84473^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor84481Form184
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756365661 (-16769) 82800 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 756365661 1146 27504 (-16769) 82800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16769) 82800 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16769) 82800 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84481Form184

namespace FusedCofactor84481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756365661) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84481^2) : False := by
  apply PowerfulCofactorCharts.exclude 84481 756365661 291 [(-16769,82800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84481Form184.verified
end FusedCofactor84481

namespace FusedCofactor84521Form200
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756127006 (-4521) 84400 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 756127006 1146 27504 (-4521) 84400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4521) 84400 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4521) 84400 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84521Form200

namespace FusedCofactor84521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756127006) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84521^2) : False := by
  apply PowerfulCofactorCharts.exclude 84521 756127006 291 [(-4521,84400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84521Form200.verified
end FusedCofactor84521

namespace FusedCofactor84529Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756079298 (-64529) 54600 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 756079298 1146 27504 (-64529) 54600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-64529) 54600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-64529) 54600 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84529Form100

namespace FusedCofactor84529Form145
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 756079298 (-42479) 73080 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 756079298 1146 27504 (-42479) 73080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-42479) 73080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-42479) 73080 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84529Form145

namespace FusedCofactor84529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 756079298) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84529^2) : False := by
  apply PowerfulCofactorCharts.exclude 84529 756079298 291 [(-64529,54600),(-42479,73080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor84529Form100.verified
  · exact FusedCofactor84529Form145.verified
end FusedCofactor84529

namespace FusedCofactor84649Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 755364574 (-33449) 77760 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 755364574 1146 27504 (-33449) 77760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-33449) 77760 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0xa0050a0410820df4500d18540010020c0038c002026040020085830010408800200a282106513698409414001008404611014481945111141ca40000000e9003622000a781e84a15243600a84489f0304cc0024401000201802d6b01431a0946e0a24201426510820420842022001360000c14400002380240180021058a45589414310320420844100100104a0210000241500420401020434000808045109048053138126407308470a00c91a838503048000540e000314a204000402000000002536102800024080440b0240048180048060183c982000d3470a0324a4c027450190094a324828615a1c459b468022500272810088d598c001840000034141244426026000200102c442aa0d1c212032e00090e08ee0827704c82008aef4c40e8a8240240080a280000208a8545406a25e010630992b107202430322409581b6004c2300420210a020020002c2008080d06714321905201a41001100916800008008c0c801009020140d05331e86000402800b200d02808b3868c080ac8000814004280aa0c71b02708c600340001123355b420105a08330935a4091080204600088004403503961be22b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-33449) 77760 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84649Form160

namespace FusedCofactor84649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 755364574) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84649^2) : False := by
  apply PowerfulCofactorCharts.exclude 84649 755364574 291 [(-33449,77760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84649Form160.verified
end FusedCofactor84649

namespace FusedCofactor84673Form48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 755221832 (-80065) 27552 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 755221832 1146 27504 (-80065) 27552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-80065) 27552 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-80065) 27552 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84673Form48

namespace FusedCofactor84673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 755221832) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84673^2) : False := by
  apply PowerfulCofactorCharts.exclude 84673 755221832 291 [(-80065,27552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84673Form48.verified
end FusedCofactor84673

namespace FusedCofactor84697Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 755079157 (-84665) 2328 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 755079157 1146 27504 (-84665) 2328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-84665) 2328 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-84665) 2328 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84697Form4

namespace FusedCofactor84697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 755079157) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84697^2) : False := by
  apply PowerfulCofactorCharts.exclude 84697 755079157 292 [(-84665,2328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84697Form4.verified
end FusedCofactor84697

namespace FusedCofactor84713Form68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754984078 (-75465) 38488 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 754984078 1146 27504 (-75465) 38488 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-75465) 38488 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0xc441425700c801104a20c0021308282d40e08648014407d480100810e48808500c17885140152244028800e0c20b24300085622238000258810703a400834147403011500810204062c841340010268829000449ad3050380a410084098882468011488400a1058280130600c75900080233513012950894152880085c2002104109e108181012c098650a0681a424446128c00e001cc1220b00a17a09400248440c201081204aa080700840d232d0010243b30091040481838049035081164361c860002c2022b02823800249831021e32a0284400910018530060902a60431098000065405402371000806120c008180b0c44110902012a4032c45ac1032002822110d04122cc48400880091cb0810240080266d10841083880e0003110910106a101216a002116804022a12652838210042101148402a002005c0e38482100042164169481a63448040108108418b41c484001a90404191881404804e22880c1c1620231084aa240434008304c49009820a843115d0000301401e4020d02602740011964a01a020400888101d88148068641801130580a0080028733040118290103e248812c00500809800000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x40028050000c092408048014827b001040004098200000010102a0c0000820000840000144301888460124a2606262076308103004804204236b02b00480002108004040920936230c0610338006482d00a500090200001041100040010250020080400001070400002020040808410010001810100008110000800a53dc253004291808b12203220280002480002101040000242080200000de09807e008400000a080500202011110006232279b08642800308760802801005020040001a80007b41118c0000050302000500209144023c884c840e24607481040a9122911380162014023400e444a244a81040970312381099089e20114482005000206050000018c4416f0000ac00010020500400a00837086000a13086cf226230004444020200500828000010803f00c83d80000200821200001040420000920000a022602246880c4a1006521de52800800044080004040c000400410808100202000010704000010080200520400100044104000020480052805a093000e604301862364824810100084200009006a06b6210210090060408637023230322924031088c061140000108000208000182a040400000020c81000104006f2094009008124818000500a001000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-75465) 38488 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84713Form68

namespace FusedCofactor84713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754984078) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84713^2) : False := by
  apply PowerfulCofactorCharts.exclude 84713 754984078 292 [(-75465,38488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84713Form68.verified
end FusedCofactor84713

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table84481 : choices 10560 32 [84481,84521,84529,84649,84673,84697,84713] #[0,3,7,5,3,0,0,3,5,7,3,19,83,3,29,11,3,13,5,3,53,0,3,5,0,3,11,0,3,0,7,3] := by unfold choices; decide +kernel
theorem exclude84481to84737 {b k x y : ℕ} (lo : 84481≤k) (hi : k<84737) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table84481 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor84481.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84481^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756365662^3*84481^2).trans z)) limit
  · apply FusedCofactor84521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756127007^3*84521^2).trans z)) limit
  · apply FusedCofactor84529.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84529^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤756079299^3*84529^2).trans z)) limit
  · apply FusedCofactor84649.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84649^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤755364575^3*84649^2).trans z)) limit
  · apply FusedCofactor84673.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84673^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤755221833^3*84673^2).trans z)) limit
  · apply FusedCofactor84697.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84697^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤755079158^3*84697^2).trans z)) limit
  · apply FusedCofactor84713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754984079^3*84713^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor84737Form76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754841516 (-73185) 42712 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 754841516 1146 27504 (-73185) 42712 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-73185) 42712 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-73185) 42712 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84737Form76

namespace FusedCofactor84737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754841516) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84737^2) : False := by
  apply PowerfulCofactorCharts.exclude 84737 754841516 292 [(-73185,42712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84737Form76.verified
end FusedCofactor84737

namespace FusedCofactor84761Form131
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754699020 (-50439) 68120 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 754699020 1146 27504 (-50439) 68120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-50439) 68120 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-50439) 68120 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84761Form131

namespace FusedCofactor84761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754699020) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84761^2) : False := by
  apply PowerfulCofactorCharts.exclude 84761 754699020 292 [(-50439,68120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84761Form131.verified
end FusedCofactor84761

namespace FusedCofactor84793Form43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754509131 (-81095) 24768 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 754509131 1146 27504 (-81095) 24768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81095) 24768 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x540e4408088010c9a6a9b900828040a00e1040100640208c8109010e0000010005611136043c0b07b8884822889221000144024c91e0b0811894964400a080320100124ae184f0114c4c6983570223010100408892300a408c0a88a041b35c3b0c921660486200400400422c3700008c22f0000018508c40120501c00048c003dbc49023010104a180418482484244220260000c610a1020100a0720820814d00003d4800209606b8a4407c4a815112c8410002b014260102c04101000052b354e04014040000a109200900018610002a38028818024001d084703bca51084b0496014f4298cb10212c1a8446a62c6ca0160428b0028607258e84060c8010280920501100182854005131402d0c5814380aaa56440a310707827464106b82082c08fc6502b800006400083810519d28983626620101c620d5a1241490de211008d1a1c08900424324040443800001918044885801c60095c0b8a004124a006c00180a282120200a222847605104b70221000e9424006080290a2538222c49430a54002044021100c4f20b4692244504cc50c50434a915e318020590c8301054809110800641ded400150925d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81095) 24768 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84793Form43

namespace FusedCofactor84793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754509131) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84793^2) : False := by
  apply PowerfulCofactorCharts.exclude 84793 754509131 292 [(-81095,24768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84793Form43.verified
end FusedCofactor84793

namespace FusedCofactor84809Form172
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754414232 (-25641) 80840 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 754414232 1146 27504 (-25641) 80840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-25641) 80840 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-25641) 80840 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84809Form172

namespace FusedCofactor84809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754414232) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84809^2) : False := by
  apply PowerfulCofactorCharts.exclude 84809 754414232 292 [(-25641,80840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84809Form172.verified
end FusedCofactor84809

namespace FusedCofactor84817Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754366793 (-82225) 20808 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 754366793 1146 27504 (-82225) 20808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-82225) 20808 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x1ba155a00420800ca81058806030003b0d2880010610d9381958908401229882258822085960b0a70000102404143001c982a2892210185c80008110931b000641098c848a02008204a450406400024210ca31909300c03302e0220162800101000447880c882006221b8031048c4118c1081f18a040a5105e0a480e0186cc0020b01020800510d0082a94c914b001960a3c8202420839621899804a2505020a04395c400c00800341469080289a110040044a0551a8101924004c132b72a040d8006010894a52b924006521002c9e00207c58240607c2204050282318004055810908280040142890000b088710020404000dc3000851002830821412c290503c04530880fc0360112228030580218011020080530c20412024882440c1084080920421209600080a1c521430e016498010204016015300580010040c2129800a050062015808809c811a0940eba10020714a0800358442144004183200b7480198225b240c00c0d04c480c816004400a40d31050205c125095160000081a80284244b14214544c242344880000804051029000e44008002cc88401840804511910847454088501c0420640000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x143020a81030a000103402000a002c15450c29002008012c3400084d18000012054800025501401100002994041402820030422460000004212b004406051442841000254040b0184000000714600c24210001400ca404090c0482008418010304d1020b024008260c0202050510c00004515050451010441d0008000080293400981000011114065020200580e000148682828408410212142011a320088010008022640110306801109006110218010102110412160010009030283816000000680240011e104410a11461400080122041400980500c02a000080460c44008020912400550012448200801118310080002a0180500c8014102240080014314428411043c4001200b000000340e0a0604800400342410442040400c2044300484400b060440132200800400880262c402142420410810a0a0b094000380d00202053014444000040c80164a00800008005c11040451050545100001845050202018320801206820459060400c1080209018481012980140004212180314700000010c06810152000410a114503011006a42100000031221060020a0141014ca000044014055200009502400000c590800161a400802004a1851541a002800201604000286040a820614000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x142140283409120410653882000d110b402a890d4000404c8b0161000096804103c820ca2111588a008291381990000448904224e1058d8405200000813463c3005110551042051044580088012d2010080cd0984928120206095906003298385820320140900046840080674ba021430a009344140041300f0041405844460501102223c02808a11213102204841260440f0060e52080040070c40002724e0040d4002c110c343894c03701c0040005030011a03410064916020c70b000021422298029821950024012201514002141106a98c86148080018404e80228139420300225c201049089110c801a96097a08001000062664a00402a0650001d408321a805a442880e401a80008bd214300c301084c0430109480860741844001890003b80858181018140014828416c20354a20143201202d2c3095004100422004621421328608042a02840021023c510b8867a1a00008104022ce01415028150451225400d2c4148003285681001630c04004a0061a224c10e10018003689c0730a001a0806396c100800a000049982121c49981900040b2030311010891102a4e2031174070316300042802238032a8680202a21405100922541240e010110956240032240201258582074101012008c025284c1411890180404c9480e2048c8300a01a218a2186a800200300518a002432088cb40130002891968304064441451009804680419000026884256132d0005000518242805455600640083120c0130301025883158005a359c281ba27ebc652),
      (71,37,5,3,0x1164729716b1d977f,0xa104a108a011410402440180984481084040e1810150405020880c1830008160084148122a06036089008000085409c0030021310016180d16807010c060da014025080088600000a6a8012a008102092424c40034000514044086476640064002a2c0111200c3d08000194404051263000368811e81408079011e40100c8ac2081001488071440021300a041100c22041c4121440c5922200443444c00201275802044020640240038c10041058908800001c6c191200036a411810004a1c10151636084708e112a020e0142c52a88121010400005030a21002028120334b12900010029b2120080000e0c14e2082800ba1d44081ba084010124a1400012a0c402100805040cc70240040ca2b1010588050869501321008008481047687402422004a0c20d2048c08102958b0870812046206a010998c0c2c0000121005920c800004a0911c8c0017114a08040218100012218408464360c4880de07081202010010009150101e82ba8280200015016da234901802b920028420804180940810088809a468b5210044103c0280a0802621017006a540189212c1c4c00b094008604d011844c40400104200c8349800089a000130007204486010280b700280988144c0c2590450324e3820082121051c0ab042820452800c82a020020562014821148a4120a98a02000e7e601711810007906120201400802410001863244291800046220c809126a04602429280ac0021900100d062a0224700106a21008f064044d81200b0902c13ac605824040611100210d2401800854a2170468081482821714401d32002c1202187909001094a30880d1062098e07280601262008d284d104610150a6201048030b4a401164729716b1d977e),
      (73,35,5,3,0x1eb22c742790b8d135f,0x300803000048060ef1014820100a016a2a80a009120000b209a440e200449a23022260002080600049008416302122821060e30808002a29425004c000060083810202060e105101020880482030151301898010200d008a028412022401914100005012aa4381300120400502300a00c4a44180000c09011044010e4000241010028452206c0004217a00c0098081008502a1000120428445801080109880869001a0219026230484219000035020224003200814c20080083a14c0008841008101040008d040c620088108309e10222805930409500049c002020013104001a83490514800b10000140439044014224212004842a8506a08404004060800c20281a0108018a06002004a280110040c43011804d42060000040a04571008014200890520200a18c042004021a1320480808a04100840a410014040d2c0210da20804010f2100210a84200427840100822d84201a5810140041289080410288080902642c2010021018c2802005048802140080475112810000030215900c4061181004400a29002003028c008402c0a021800830100101082b040aa109002421221401904e101400004680090504960ac001046400202001c90005481064d00a22043c860840880a31810588001040408041088001942e080080219408026001220204600004c21090623204c202c004b0808c8400c400d110a1024000428050804080c801802f5210001b022510a00404120001384011044048180000c1129180280420500102400640e12ba40500004144c012202410a028805802040088c064540602090088204045043830202040f0803000019005214a2200080863830420a24606341080490003008000032220622c9100238112c826800024480280aa2b40280402094047b8300900006008063eb22c742790b8d135e),
      (79,28,4,3,0x130b409e755186fd2f37,0x1b4249251b02007800de14710041ae1041129ef0001000e30202600204211901d01808230ab6ed4014e029c0cd431a6a80400020b000002540d0204b0c4000088420880820103438023738a2b6888412f01931ca45222a410108912d4a20e637000585533c0290108b0d390264002088c006d800200083243940c8f34428110170d025030200020024040808400048042130001c9a0271227ca2024251d0401a0200420a0810040550cd70203630d01d04491a02b220070a8a85233ca4a438b8451104ca408c502e108b009b1618b88b127857882a4c1020b08506419861b138404ab0228a0040042405000201662291127504cc7e401038c1807611080d040df804001820602201201809051020411020d000c003008021844000110840a4802409280000010e820942014176447109a4a1c4600061d030c84bdd04c0008074208838001002422016400840008100c8a821030020950000408138078d115a884080d349204011040210085048041662026650c860282bd04c2aa08000400008031c490c4182d624d4030380034450410102402008431a284de01a062e52024800a128904a000800017092c15c0131562c024458602c9853581104d429182b418014962368147080081100a02020850190c404c8000100200108ec7504ee1590100c00c581c2c2c4bab09041591004293180f1ca525522105605029c008153caba10009114108881020041042120000834004a014208401410b326067ab448602112980040038010103904120002004401c0205000040808421481032089f20000842800020005040000410806b2442002831a0c0802004120000491a848021b2093714b8208031120200140000c5903c200822bca9d1082c19232c41408543633c102002a040001590040248003545f09219148b1a280404002114900028602b402180400700080000e4c88401000508002400c841100008005400600b25600815605129839964040c920b3407bc4561430480102009810830000a000200043894000e081029341e0402241636b9901006803200002460204018500444442040028080000000000000000000),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x8a2101016220485520c5c0420000e4564c29402000210e3c40e00509003159216083010403e088342e24401ac40310400800692021a44700288260201200504a087108a20194440954244004104e8900c04084a0408125002648439ec06c2454260218200486246c504066501005405bc82108888106a4102069bf0038cc0820011c0200424120c420820e00208583800200c00448008132a864204009826474518202638043149e408c9b01100480504000a00530854204406d038a0051800408300110920890049022020028d3018c1c1015031c004280459c220142180418044c61044118a014062201384234d04089806017410018085020801a0d8233c082c809402080ad80740423a2246c2388024c04962b4021115030c8a010810748242d3020341840022c8d4a6096c25008c05294305401a0da020d1c4ca80c024002345040816014801200806c60851482cd008006a86860a05002820113d08200812200d000a5040420122a0363846a2692e000050022d228190200ec2501081f0ad001602620085a12609200250a4293020040e007411822c9021020183613a1e20311008902150016d07e404248800420010a00e0402926908801040c00ba02ba34868410020084382080252110002844854008cd82210803202104020423cb100202440802220026832223e8090805c0434526140482105524310144010285110103c0410511121150b85a48050c00a175080310215000208300860008061a1088883c2002081481010023a8b0404008005400e804a240901c00037a0010488904044301092002084204001c140780018001801648c456042010447aa9a08e040c04218022842954024040406801080192f8f20012231014c0201480e004020088b90a42085a409310104814f28c42a201c8918020c18600039ae1a80600920a4c50918098032001d40018061081021002801030c09a30021814098439318818a6248103520620e410091e2ba0217120a042386000844008215018104f08408024040480a24aa1210c0109608a101445800012100600812030068a0e1600001a8902294084805ba841819120c921004600200280f6203815407481224006290248a026a2201023a290105c0002208842920a2082296083201008006a40e2538009222300c2440c4206483008000c2ba8008000000000000000000000),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x98788dfab294d5fb11e192098788dfab294d5fb11e1b2098788dfab294d5fb11e032098788dfab294d5fb11fc32098788dfab294d5fb113c32098788dfab294d5fb123c32098788dfab294d5fb223c32098788dfab294d5fb623c32098788dfab294d5ff623c32098788dfab294d5bf623c32098788dfab294d6bf623c32098788dfab294dabf623c32098788dfab2949abf623c32098788dfab2929abf623c32098788dfab2929abf623c32098788dfab2529abf623c32098788dfab6529abf623c32098788dfad6529abf623c32098788dfb56529abf623c32098788dff56529abf623c32098788dbf56529abf623c320987889bf56529abf623c320987891bf56529abf623c320987911bf56529abf623c320987f11bf56529abf623c320980f11bf56529abf623c3209b0f11bf56529abf623c320930f11bf56529abf623c320130f11bf56529abf623c324130f11bf56529abf623c324130f11bf56529abf623c264130f11bf56529abf623c864130f11bf56529abf623f864130f11bf56529abf6207864130f11bf56529abf6247864130f11bf56529abf6c47864130f11bf56529abf6c47864130f11bf56529abfec47864130f11bf56529ab7ec47864130f11bf56529a57ec47864130f11bf56529b57ec47864130f11bf56529357ec47864130f11bf56525357ec47864130f11bf565a5357ec47864130f11bf564a5357ec47864130f11bf56ca5357ec47864130f11bf4aca5357ec47864130f11bfeaca5357ec47864130f11bfeaca5357ec47864130f11b7eaca5357ec47864130f1037eaca5357ec47864130f1237eaca5357ec47864130f6237eaca5357ec47864130de237eaca5357ec478641301e237eaca5357ec478641361e237eaca5357ec478641261e237eaca5357ec478640261e237eaca5357ec478648261e237eaca5357ec4786c8261e237eaca5357ec4780c8261e237eaca5357ec47b0c8261e237eaca5357ec46f0c8261e237eaca5357ec48f0c8261e237eaca5357ec08f0c8261e237eaca5357ed88f0c8261e237eaca5357fd88f0c8261e237eaca5357fd88f0c8261e237eaca5352fd88f0c8261e237eaca536afd88f0c8261e237eaca526afd88f0c8261e237eaca5a6afd88f0c8261e237eaca4a6afd88f0c8261e237eac94a6afd88f0c8261e237ead94a6afd88f0c8261e237ea594a6afd88f0c8261e237ed594a6afd88f0c8261e237fd594a6afd88f0c8261e236fd594a6afd88f0c8261e236fd594a6afd88f0c8261e246fd594a6afd88f0c8261e046fd594a6afd88f0c8261fc46fd594a6afd88f0c82613c46fd594a6afd88f0c82643c46fd594a6afd88f0c824c3c46fd594a6afd88f0c824c3c46fd594a6afd88f0c8)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-82225) 20808 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84817Form36

namespace FusedCofactor84817Form159
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754366793 (-34255) 77592 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 754366793 1146 27504 (-34255) 77592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-34255) 77592 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x801300ea428223104321000c11482a28012610702b4049c20402004af8028a11e8300a10101c0045008912a0c46a1000c24d0420382046900007120c02e282c100258d18081020402a294116408002c8210702832d6488000241119021008256821400844a200589ae30060c80140a520322b31004003a100114a82910a0421e420821001e050a619034808000c521888909604500d04483380070c08849000a417a60105520481080502002d312c084038120208900cdc209a2042b024807044043400061386c306490007105035002214054c7840902418032860022a600001908c20658040023b100a80a230d0181003048530095201024220c414004c0835a220848cd12082c22040810d389001104208422d990040089088c0007011c10015a1202158202a64854402016880a2021080210705c703a0040054021a09a108002104868020122c6581290848e0b46084204011898202095801e0c04511c80480824552108c4046800248c830400b08800ba88c215041802c1009e00a03020526988002e4062e02044400810168801826160128113850004014068327c08094188020ca40402800d20449800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-34255) 77592 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84817Form159

namespace FusedCofactor84817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754366793) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84817^2) : False := by
  apply PowerfulCofactorCharts.exclude 84817 754366793 292 [(-82225,20808),(-34255,77592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor84817Form36.verified
  · exact FusedCofactor84817Form159.verified
end FusedCofactor84817

namespace FusedCofactor84857Form139
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 754129711 (-46215) 71168 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 754129711 1146 27504 (-46215) 71168 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-46215) 71168 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x141100190c8018483013584207084203c80aa4e0031841400011644454a700383000030c8403408c084100412085558b0150042b2014c002030015100b0a1802000ce408008806050692042002fa98019a340080800186d020051a4432010222008910c980002804602a01920347000019881035b251004a30ea002912133b480842a0c01818681321212804389003406e9081590d2128c220a900008a00930602500820411082ca0a8910e80b8448a829a08041020805203064802880004a83218a42584d4084bb0160048e100a4242640b0c0c0182a108096e64244a002b8629004526d60408c80000716024c02a03100a0000c98448802220402e112c500205b080008080162cc20cafa0021024a05030088008139800200c286804540060200194226a10054068d450824100410818816010986000460e0072951111440001410c601392a809e0210870210d6406090800984c0044142d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x1728e12f8000102c204a0400a26980184d12cf0024a09d8113081090a8ba916739420228884203a0804c030c00518142c5302ac9a0a016240805004073301e6a410817041483400084030703100001440cce4138208188358b450058488a0080282204a018011886b038a10cc0c9013961b80420e3202e701d0902888684010a4000b9328060445a0229d64058bc01a8812d1806200471a32b0885c48a41120a286c78000986c21a8800a2c014628000111048b158081d85448168c58bc430208000d6d0ad10d4302069692641b08a1006487c003c6d49084870001042600c4b0204040a445212080c9010820100590000990918200085840e0432480e22d4180b0552cc042511489b82282810342215000154402604082903940061180100141902800100882f07500816143588a683044084889800240512200448046a000911224062114c2998805293204887458404b1a308006806d4002c2099b20346a00520a1185c1d859010c469c030005402100ac81c9812085355010c298504080149449831c10052e040240308030c90010a0ce1808c0012104e2090a0101dc412054044151c5ac03081200820000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-46215) 71168 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84857Form139

namespace FusedCofactor84857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 754129711) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84857^2) : False := by
  apply PowerfulCofactorCharts.exclude 84857 754129711 292 [(-46215,71168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84857Form139.verified
end FusedCofactor84857

namespace FusedCofactor84881Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 753987552 (-76431) 36920 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 753987552 1146 27504 (-76431) 36920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-76431) 36920 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-76431) 36920 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84881Form65

namespace FusedCofactor84881Form191
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 753987552 (-11919) 84040 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 753987552 1146 27504 (-11919) 84040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11919) 84040 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,5,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11919) 84040 1146 27504 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84881Form191

namespace FusedCofactor84881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 753987552) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84881^2) : False := by
  apply PowerfulCofactorCharts.exclude 84881 753987552 292 [(-76431,36920),(-11919,84040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor84881Form65.verified
  · exact FusedCofactor84881Form191.verified
end FusedCofactor84881

namespace FusedCofactor84913Form153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 753798110 (-38095) 75888 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 753798110 1144 27456 (-38095) 75888 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-38095) 75888 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-38095) 75888 1144 27456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84913Form153

namespace FusedCofactor84913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 753798110) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84913^2) : False := by
  apply PowerfulCofactorCharts.exclude 84913 753798110 292 [(-38095,75888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84913Form153.verified
end FusedCofactor84913

namespace FusedCofactor84961Form81
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 753514170 (-71839) 45360 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 753514170 1144 27456 (-71839) 45360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-71839) 45360 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-71839) 45360 1144 27456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84961Form81

namespace FusedCofactor84961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 753514170) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84961^2) : False := by
  apply PowerfulCofactorCharts.exclude 84961 753514170 292 [(-71839,45360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84961Form81.verified
end FusedCofactor84961

namespace FusedCofactor84977Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 753419583 (-31185) 79048 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 753419583 1144 27456 (-31185) 79048 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31185) 79048 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31185) 79048 1144 27456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor84977Form164

namespace FusedCofactor84977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 753419583) (cop : x.Coprime y) (eq : x^4+y^4=b^3*84977^2) : False := by
  apply PowerfulCofactorCharts.exclude 84977 753419583 292 [(-31185,79048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor84977Form164.verified
end FusedCofactor84977

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table84737 : choices 10592 32 [84737,84761,84793,84809,84817,84857,84881,84913,84961,84977] #[0,5,3,0,103,3,5,0,3,0,0,3,7,37,3,0,5,3,0,7,3,5,0,3,13,157,3,11,0,3,0,5] := by unfold choices; decide +kernel
theorem exclude84737to84993 {b k x y : ℕ} (lo : 84737≤k) (hi : k<84993) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table84737 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor84737.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84737^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754841517^3*84737^2).trans z)) limit
  · apply FusedCofactor84761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754699021^3*84761^2).trans z)) limit
  · apply FusedCofactor84793.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84793^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754509132^3*84793^2).trans z)) limit
  · apply FusedCofactor84809.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84809^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754414233^3*84809^2).trans z)) limit
  · apply FusedCofactor84817.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84817^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754366794^3*84817^2).trans z)) limit
  · apply FusedCofactor84857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤754129712^3*84857^2).trans z)) limit
  · apply FusedCofactor84881.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84881^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤753987553^3*84881^2).trans z)) limit
  · apply FusedCofactor84913.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84913^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤753798111^3*84913^2).trans z)) limit
  · apply FusedCofactor84961.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84961^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤753514171^3*84961^2).trans z)) limit
  · apply FusedCofactor84977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (84977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤753419584^3*84977^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt83201:k<83457
  · exact exclude83201to83457 (by omega) (by omega) pr co eq lim
  by_cases lt83457:k<83713
  · exact exclude83457to83713 (by omega) (by omega) pr co eq lim
  by_cases lt83713:k<83969
  · exact exclude83713to83969 (by omega) (by omega) pr co eq lim
  by_cases lt83969:k<84225
  · exact exclude83969to84225 (by omega) (by omega) pr co eq lim
  by_cases lt84225:k<84481
  · exact exclude84225to84481 (by omega) (by omega) pr co eq lim
  by_cases lt84481:k<84737
  · exact exclude84481to84737 (by omega) (by omega) pr co eq lim
  exact exclude84737to84993 (by omega) (by omega) pr co eq lim
