import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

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


namespace FusedCofactor72977Form151
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 833899724 (-27375) 67648 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 833899724 1204 28896 (-27375) 67648 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27375) 67648 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27375) 67648 1204 28896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor72977Form151

namespace FusedCofactor72977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 833899724) (cop : x.Coprime y) (eq : x^4+y^4=b^3*72977^2) : False := by
  apply PowerfulCofactorCharts.exclude 72977 833899724 271 [(-27375,67648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor72977Form151.verified
end FusedCofactor72977

namespace FusedCofactor73009Form145
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 833656040 (-30959) 66120 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 833656040 1204 28896 (-30959) 66120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-30959) 66120 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-30959) 66120 1204 28896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73009Form145

namespace FusedCofactor73009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 833656040) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73009^2) : False := by
  apply PowerfulCofactorCharts.exclude 73009 833656040 271 [(-30959,66120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73009Form145.verified
end FusedCofactor73009

namespace FusedCofactor73049Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 833351684 (-70599) 18760 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 833351684 1204 28896 (-70599) 18760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-70599) 18760 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-70599) 18760 1204 28896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73049Form35

namespace FusedCofactor73049Form157
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 833351684 (-23751) 69080 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 833351684 1204 28896 (-23751) 69080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23751) 69080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x10180c107904890c0544295809400010108812a4d00ad164cc2043180062160800143894b84451086194004012b91411000810b54c0000818509485914008051862b0600413006249104038001540a09030485048060256a429800c0001016e8020a0822224802500814588a268491408905508364112007706284484244006405190182061b0430000481a6b24201257620041a88a09e0108345052201b00235a8088b100810f00020a4403c041098003042580351d20200f1005350608000f93130030e2c009181a101138270a0242592118a0c0885c880400464015062480400c6084802146130060c0020008a9e200025040d01100a07400480020c9a2318041b1506120e70100471390020800dc0020320140b0820810201612092080a4124c028c0043040002c880a11a1275008c00420e01462048220802214b000200151c2a080c32980310185444701208038009d85a0500601011230a472830a0070140700a8822480f9026241008081158a000a401414b07903212a9326020000038884042382098c04a0802948852011044012319000a0004900420d2168812094820520ab4011180003070b8000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0xa938d168504c06286638e0d093f1a8230ab914093a2262248d0d006a0dc68e190a03ea0343226b496c4ce829e0204a8a604f39b319afa000fe8346119c2e82b0a022872b24805ab172cd2d6821c0499a7d341b1a848a944b003f1c1408122b0802f6b651180654440f5d1026c1136b5430228e282730d83e0204e2cc03f966c45804e8a8dde069146810810ed0c72cc58134d492204600db8948642ac696a1eca4521826365870470c12a0e54f0761887fb69c404816982086b4313c92a2889fccb8d1450c60280877c22083c23ab193689536053a06ea88fad5131014d56222996171e8808bc7434ca2235594046455af88abb02e5036548b64c6ae21e08221f7080a031851458e99fc88a2a49e4616b0820cb409011cb6ff08c370795382a41871070d36320c25129bc2b4b1aa130948ed80310224959640d19a7185b840840b144b03dd8a8b900d11b34fe019a390203e0d86720a38a206156b6441b2045d781115300c4536b7a0086a2408141c7e006914a890ac6c165f2cc901c20b5a59a746ad00926a70a20286a0ba1cc43160bf8002facc66ce790328a90203ca0b991b496b2261602be0284c38b1d82b0058589223222e48144ea8620ac7e485838e330a3019050b458e4a8000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x142140283409120410653882000d110b402a890d4000404c8b0161000096804103c820ca2111588a008291381990000448904224e1058d8405200000813463c3005110551042051044580088012d2010080cd0984928120206095906003298385820320140900046840080674ba021430a009344140041300f0041405844460501102223c02808a11213102204841260440f0060e52080040070c40002724e0040d4002c110c343894c03701c0040005030011a03410064916020c70b000021422298029821950024012201514002141106a98c86148080018404e80228139420300225c201049089110c801a96097a08001000062664a00402a0650001d408321a805a442880e401a80008bd214300c301084c0430109480860741844001890003b80858181018140014828416c20354a20143201202d2c3095004100422004621421328608042a02840021023c510b8867a1a00008104022ce01415028150451225400d2c4148003285681001630c04004a0061a224c10e10018003689c0730a001a0806396c100800a000049982121c49981900040b2030311010891102a4e2031174070316300042802238032a8680202a21405100922541240e010110956240032240201258582074101012008c025284c1411890180404c9480e2048c8300a01a218a2186a800200300518a002432088cb40130002891968304064441451009804680419000026884256132d0005000518242805455600640083120c0130301025883158005a359c281ba27ebc652)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23751) 69080 1204 28896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73049Form157

namespace FusedCofactor73049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 833351684) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73049^2) : False := by
  apply PowerfulCofactorCharts.exclude 73049 833351684 271 [(-70599,18760),(-23751,69080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor73049Form35.verified
  · exact FusedCofactor73049Form157.verified
end FusedCofactor73049

namespace FusedCofactor73121Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 832804544 (-19329) 70520 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 832804544 1204 28896 (-19329) 70520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-19329) 70520 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-19329) 70520 1204 28896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73121Form164

namespace FusedCofactor73121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 832804544) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73121^2) : False := by
  apply PowerfulCofactorCharts.exclude 73121 832804544 271 [(-19329,70520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73121Form164.verified
end FusedCofactor73121

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table72961 : choices 9120 32 [72977,73009,73049,73121] #[7,3,0,5,3,37,0,3,5,199,3,0,43,3,7,107,3,67,5,3,0,7,3,5,191,3,19,13,3,53,71,3] := by unfold choices; decide +kernel
theorem exclude72961to73217 {b k x y : ℕ} (lo : 72961≤k) (hi : k<73217) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table72961 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl
  · apply FusedCofactor72977.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (72977^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤833899725^3*72977^2).trans z)) limit
  · apply FusedCofactor73009.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73009^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤833656041^3*73009^2).trans z)) limit
  · apply FusedCofactor73049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤833351685^3*73049^2).trans z)) limit
  · apply FusedCofactor73121.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73121^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤832804545^3*73121^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor73361Form56
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 830987209 (-67089) 29680 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 830987209 1202 28848 (-67089) 29680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-67089) 29680 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-67089) 29680 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73361Form56

namespace FusedCofactor73361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 830987209) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73361^2) : False := by
  apply PowerfulCofactorCharts.exclude 73361 830987209 271 [(-67089,29680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73361Form56.verified
end FusedCofactor73361

namespace FusedCofactor73369Form188
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 830926802 (-2681) 73320 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 830926802 1202 28848 (-2681) 73320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2681) 73320 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2681) 73320 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73369Form188

namespace FusedCofactor73369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 830926802) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73369^2) : False := by
  apply PowerfulCofactorCharts.exclude 73369 830926802 271 [(-2681,73320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73369Form188.verified
end FusedCofactor73369

namespace FusedCofactor73417Form61
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 830564590 (-65975) 32208 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 830564590 1202 28848 (-65975) 32208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-65975) 32208 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-65975) 32208 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73417Form61

namespace FusedCofactor73417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 830564590) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73417^2) : False := by
  apply PowerfulCofactorCharts.exclude 73417 830564590 271 [(-65975,32208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73417Form61.verified
end FusedCofactor73417

namespace FusedCofactor73433Form148
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 830443940 (-29625) 67192 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 830443940 1202 28848 (-29625) 67192 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-29625) 67192 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,6,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-29625) 67192 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73433Form148

namespace FusedCofactor73433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 830443940) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73433^2) : False := by
  apply PowerfulCofactorCharts.exclude 73433 830443940 271 [(-29625,67192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73433Form148.verified
end FusedCofactor73433

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table73217 : choices 9152 32 [73361,73369,73417,73433] #[211,5,3,7,11,3,5,47,3,83,7,3,167,19,3,11,5,3,0,0,3,5,23,3,7,0,3,0,271,3,29,5] := by unfold choices; decide +kernel
theorem exclude73217to73473 {b k x y : ℕ} (lo : 73217≤k) (hi : k<73473) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table73217 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl
  · apply FusedCofactor73361.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73361^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤830987210^3*73361^2).trans z)) limit
  · apply FusedCofactor73369.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73369^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤830926803^3*73369^2).trans z)) limit
  · apply FusedCofactor73417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤830564591^3*73417^2).trans z)) limit
  · apply FusedCofactor73433.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73433^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤830443941^3*73433^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor73529Form77
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 829720960 (-61671) 40040 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 829720960 1202 28848 (-61671) 40040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-61671) 40040 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-61671) 40040 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73529Form77

namespace FusedCofactor73529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 829720960) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73529^2) : False := by
  apply PowerfulCofactorCharts.exclude 73529 829720960 272 [(-61671,40040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73529Form77.verified
end FusedCofactor73529

namespace FusedCofactor73553Form112
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 829540461 (-48465) 55328 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 829540461 1202 28848 (-48465) 55328 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-48465) 55328 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x41c90200044a02490225002406400210015082124022020820a400001c64290a801240202200c23211000180880118830909008402240b40948000004aa101400030023006440080410298200740021008c08280418084b001281110a00018020640601080068080348900282030302a8200080262080a60820652195002000004006a4200880980810180280556800009085060042001c012001c03300602064000087224400406600b3180400000800844208060914010264183810100b610005001608006288208021024011820010e90044801a008001001c08d00004688448c00222200189108b100005881c004000802c0091004b840020c4012042008208a3000834005000436804040e0c13204014483008211080080000100c66803301001122708000130203006601c002401c00210030508480000b5500a00c04080c80880212b0010000020054c2530208328082320080020aa0606020a0048960080b00084030130200c000284440a40069080c100a0818804200170020ca0410080113006200600014042a9000000948168122010804848608c400880c000442621802202012400a84a131c000012820820220124208540042001301200522049202910002049c100000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-48465) 55328 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73553Form112

namespace FusedCofactor73553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 829540461) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73553^2) : False := by
  apply PowerfulCofactorCharts.exclude 73553 829540461 272 [(-48465,55328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73553Form112.verified
end FusedCofactor73553

namespace FusedCofactor73561Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 829480316 (-22361) 70080 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 829480316 1202 28848 (-22361) 70080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-22361) 70080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,6,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-22361) 70080 1202 28848 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73561Form160

namespace FusedCofactor73561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 829480316) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73561^2) : False := by
  apply PowerfulCofactorCharts.exclude 73561 829480316 272 [(-22361,70080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73561Form160.verified
end FusedCofactor73561

namespace FusedCofactor73609Form180
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 829119677 (-8809) 73080 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 829119677 1200 28800 (-8809) 73080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8809) 73080 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xa20060410c204c048028160062c0980220001270009a40051084054185a014065200414042002903120021a61d00000214a9082400198900e018a543881600086c820110081480018544162c9220900680820061481030ea00a88401441410401000e1e08024031844426453042104802b4140e12204000244450a9b100540600b60911103c220d0402400892058a14088400008008b4239301061188011410e2400610201a102790600808016813a6204204f0984480000cc484099410408ad212001003a00ab04801948551802c0a00c18080042800494058c1610910d2004328220b128002e45920310822022058f40180808802630594c62400509450b0000338225000da8831402e903030104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8809) 73080 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73609Form180

namespace FusedCofactor73609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 829119677) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73609^2) : False := by
  apply PowerfulCofactorCharts.exclude 73609 829119677 272 [(-8809,73080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73609Form180.verified
end FusedCofactor73609

namespace FusedCofactor73657Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828759430 (-71065) 19368 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 828759430 1200 28800 (-71065) 19368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-71065) 19368 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-71065) 19368 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73657Form36

namespace FusedCofactor73657Form179
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828759430 (-9575) 73032 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 828759430 1200 28800 (-9575) 73032 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-9575) 73032 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-9575) 73032 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73657Form179

namespace FusedCofactor73657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 828759430) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73657^2) : False := by
  apply PowerfulCofactorCharts.exclude 73657 828759430 272 [(-71065,19368),(-9575,73032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor73657Form36.verified
  · exact FusedCofactor73657Form179.verified
end FusedCofactor73657

namespace FusedCofactor73673Form43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828639435 (-69975) 23048 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 828639435 1200 28800 (-69975) 23048 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-69975) 23048 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x1221e21390910062380425900806480d24085408c028400a0420ccf800e291c310183000040006808c029b04085b00800d156008c806154005805c06028019026189021910a44280004818c00a8a802019c2900f248400016400810500425ac40c80142000150da024ec08a0100621036a2a10440028320314243a011002414208058255a58262500400a0008621998005499048d04007104530400a81801a391a621900b24000810000024210ee0a21214008e9420c423d80160902086200445342012048d820e09828a021225454304008c594010a0388010c021222200414001816600c042427008911a20c0200107300050911050824024400010640970d2a88121136480c2200081405888498820890024ba008200101058842030c8243c81480048100a44a085020b510082400408206546050a20414062220884058c10240404a23653284001080a48481608043072cf088000290800c6c11c01510400940152904e05420090480818600c81000ee8282900c420020141f0030228012c194022610d0183048400a15041000854060f2080d851800502020207520c061a82008041206a001621085d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x428e88000144600011201204404400c540108320248200a0c022840501044014e48120201a00002111101088080901003080120042600120014800c006605418520300010060c000001030038c6000210008084542184042c01001912a0010004d0502210840a000e12880400007870248050104248001a5c0200402910021100058028020088030018108028205410a48902a028050400c433000401100022128000186080704c0020886188400004800090208140813090b44008811040061200004124800e448082051044010004000a90052802b000000000402f100006c000240026b200120001b000047a010000000006a00a5004a800100140110450208091300092410000243041044088011684844081408204800090000108c3088200990700830c0000a022000440100066318010500a02a048928415020a00840400600880200a00d0004420044a0102201d2c00092104050092070f00001008a4380028108422050590004002a44c00401a1010c214108080042000318e006040000018304400060250c15031001800940024003210024008600404808088404444200402c02024093940110405010a20182802092026084015100110110240244040311400008b8a108ec196bf5a60dc4),
      (67,7,5,3,0x359c281ba27ebc653,0xc048a041701005244028a231510068a020c0000000195f8d0c0d5c202002942100a2310c8701080121910a4b2240028020158c1010e0a2840a086e000e0209810087c0600080f600ac024151018429180940015c0c98011142244890220116602404066448481210868280a1a000c060c2c1828070bd4014278004108012080170501c151202110401a498005142f0810c51618420a0041920080428c1062508a50a0150aa902000402c48c02c08885441000002165c4d21e008228202a30a30189208014940b0212236049094c0029800404818c3c0800d00390008442198cc8422428350488a14002a12080e00204385881600802449260d980251011894090204a1499f4000222e20000898472022100101a0c0440b82a0780300c1100971222006a0410811020068c8c4a82550409120021115443482022926804844403e00508814a00294508010084824b5220ca108c1008c108e18104169008480d212025a5b0102004248142402015281609501218082070c1c02309110600518204c912324401007208101b041a68922882400307156080402888050508639c0084180428402ea00d4002000f4854a421081624a000e00d4098003009c0a041194410600c908a23040494410cc0112448800046bb0004a21f00c340101c0600321204120024da4108040204817319c01219192101804888822802280aaa220b40000446101c0c14245990148c0ce044020202180acc700008487021822440430003e636002b600085d0004a63d7e45d81439ac),
      (71,37,5,3,0x1164729716b1d977f,0xc1ad103010008200000d0014471030005008002c4803208a4100a808053800001189000102c608c0000905082c20020265810c00001071469a1190251044440004080b125c000a0382010004c0c240000010004709408c070114139a40e8521404a0cf00480280400040011f40b40c9c300050081a095031894c14c40001815200186400c1032908208a810004048c10041b0a8f6082044082d402c02090000a000800a098443204a802088012028001a824103914449c01950802b21188305c94418440005c4e0432507444620505d00001048010300422501310100802821a957900045188020889000b21002812280e021cc28419928030040902a90058100100000a00b4801112c1040ea0929021c8b2021222504c100400c0110d0702145012511929062702b8a003003469142289300006544623810024024d110000818852c0000a040240064a008084282004c0106c21001369150d2c6400224004040a220006c384005952231880c30a90005e1899030020409028047012822800ced24890940e00c08328140000012909018028208915a985c0008c1410a03a8933a1014040091083151004a80d01840040440110087808010840431000f2612b44881106100844004094cc1b1355816900406580500baa28600c040432000820190058091284165cc06600854a0a483705010218106402100b10225800018a04180044028031e9700990105438820000080c482284351c280403246814921801200fc6422c30408088604a1430509ba0481040c041128105061390a000016705139098051821d8084a192290c102f002219314463001406950006cd562070524012430055944101100e0cc8490f7ee9b8d68e94e26880)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-69975) 23048 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73673Form43

namespace FusedCofactor73673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 828639435) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73673^2) : False := by
  apply PowerfulCofactorCharts.exclude 73673 828639435 272 [(-69975,23048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73673Form43.verified
end FusedCofactor73673

namespace FusedCofactor73681Form159
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828579454 (-23119) 69960 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 828579454 1200 28800 (-23119) 69960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23119) 69960 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23119) 69960 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73681Form159

namespace FusedCofactor73681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 828579454) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73681^2) : False := by
  apply PowerfulCofactorCharts.exclude 73681 828579454 272 [(-23119,69960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73681Form159.verified
end FusedCofactor73681

namespace FusedCofactor73721Form136
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828279709 (-36729) 63920 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (9,32), (9,44), (17,0), (17,12), (17,32), (17,44), (20,15), (20,23), (20,39), (20,47), (32,15), (32,23), (32,39), (32,47), (33,32), (33,44), (36,23), (36,47), (41,0), (41,12), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 828279709 1200 28800 (-36729) 63920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-36729) 63920 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-36729) 63920 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73721Form136

namespace FusedCofactor73721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 828279709) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73721^2) : False := by
  apply PowerfulCofactorCharts.exclude 73721 828279709 272 [(-36729,63920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73721Form136.verified
end FusedCofactor73721

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table73473 : choices 9184 32 [73529,73553,73561,73609,73657,73673,73681,73721] #[3,197,13,3,5,11,3,0,151,3,0,0,3,7,5,3,11,0,3,5,7,3,47,0,3,0,0,3,13,5,3,0] := by unfold choices; decide +kernel
theorem exclude73473to73729 {b k x y : ℕ} (lo : 73473≤k) (hi : k<73729) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table73473 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor73529.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73529^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤829720961^3*73529^2).trans z)) limit
  · apply FusedCofactor73553.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73553^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤829540462^3*73553^2).trans z)) limit
  · apply FusedCofactor73561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤829480317^3*73561^2).trans z)) limit
  · apply FusedCofactor73609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤829119678^3*73609^2).trans z)) limit
  · apply FusedCofactor73657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤828759431^3*73657^2).trans z)) limit
  · apply FusedCofactor73673.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73673^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤828639436^3*73673^2).trans z)) limit
  · apply FusedCofactor73681.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73681^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤828579455^3*73681^2).trans z)) limit
  · apply FusedCofactor73721.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73721^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤828279710^3*73721^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor73729Form127
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828219793 (-41471) 60960 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 828219793 1200 28800 (-41471) 60960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-41471) 60960 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-41471) 60960 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73729Form127

namespace FusedCofactor73729Form152
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 828219793 (-27521) 68400 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 828219793 1200 28800 (-27521) 68400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-27521) 68400 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-27521) 68400 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73729Form152

namespace FusedCofactor73729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 828219793) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73729^2) : False := by
  apply PowerfulCofactorCharts.exclude 73729 828219793 272 [(-41471,60960),(-27521,68400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor73729Form127.verified
  · exact FusedCofactor73729Form152.verified
end FusedCofactor73729

namespace FusedCofactor73817Form91
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 827561428 (-57255) 46592 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 827561428 1200 28800 (-57255) 46592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-57255) 46592 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-57255) 46592 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73817Form91

namespace FusedCofactor73817Form104
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 827561428 (-52185) 52208 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 827561428 1200 28800 (-52185) 52208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-52185) 52208 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-52185) 52208 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73817Form104

namespace FusedCofactor73817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 827561428) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73817^2) : False := by
  apply PowerfulCofactorCharts.exclude 73817 827561428 272 [(-57255,46592),(-52185,52208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor73817Form91.verified
  · exact FusedCofactor73817Form104.verified
end FusedCofactor73817

namespace FusedCofactor73841Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 827382100 (-73041) 10840 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 827382100 1200 28800 (-73041) 10840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-73041) 10840 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-73041) 10840 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73841Form20

namespace FusedCofactor73841Form79
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 827382100 (-61359) 41080 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 827382100 1200 28800 (-61359) 41080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-61359) 41080 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-61359) 41080 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73841Form79

namespace FusedCofactor73841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 827382100) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73841^2) : False := by
  apply PowerfulCofactorCharts.exclude 73841 827382100 272 [(-73041,10840),(-61359,41080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor73841Form20.verified
  · exact FusedCofactor73841Form79.verified
end FusedCofactor73841

namespace FusedCofactor73849Form45
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 827322346 (-69799) 24120 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 827322346 1200 28800 (-69799) 24120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-69799) 24120 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-69799) 24120 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73849Form45

namespace FusedCofactor73849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 827322346) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73849^2) : False := by
  apply PowerfulCofactorCharts.exclude 73849 827322346 272 [(-69799,24120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73849Form45.verified
end FusedCofactor73849

namespace FusedCofactor73897Form76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 826964048 (-62345) 39672 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 826964048 1200 28800 (-62345) 39672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-62345) 39672 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,6,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-62345) 39672 1200 28800 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73897Form76

namespace FusedCofactor73897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 826964048) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73897^2) : False := by
  apply PowerfulCofactorCharts.exclude 73897 826964048 272 [(-62345,39672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73897Form76.verified
end FusedCofactor73897

namespace FusedCofactor73961Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 826486919 (-70761) 21520 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 826486919 1198 28752 (-70761) 21520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-70761) 21520 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,7,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-70761) 21520 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor73961Form40

namespace FusedCofactor73961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 826486919) (cop : x.Coprime y) (eq : x^4+y^4=b^3*73961^2) : False := by
  apply PowerfulCofactorCharts.exclude 73961 826486919 272 [(-70761,21520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor73961Form40.verified
end FusedCofactor73961

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table73729 : choices 9216 32 [73729,73817,73841,73849,73897,73961] #[0,3,5,131,3,71,11,3,109,7,3,0,5,3,0,0,3,5,31,3,37,0,3,7,29,3,107,5,3,0,7,3] := by unfold choices; decide +kernel
theorem exclude73729to73985 {b k x y : ℕ} (lo : 73729≤k) (hi : k<73985) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table73729 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor73729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤828219794^3*73729^2).trans z)) limit
  · apply FusedCofactor73817.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73817^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤827561429^3*73817^2).trans z)) limit
  · apply FusedCofactor73841.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73841^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤827382101^3*73841^2).trans z)) limit
  · apply FusedCofactor73849.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73849^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤827322347^3*73849^2).trans z)) limit
  · apply FusedCofactor73897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤826964049^3*73897^2).trans z)) limit
  · apply FusedCofactor73961.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (73961^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤826486920^3*73961^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor74017Form24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 826069996 (-72865) 13008 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 826069996 1198 28752 (-72865) 13008 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-72865) 13008 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-72865) 13008 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74017Form24

namespace FusedCofactor74017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 826069996) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74017^2) : False := by
  apply PowerfulCofactorCharts.exclude 74017 826069996 273 [(-72865,13008)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74017Form24.verified
end FusedCofactor74017

namespace FusedCofactor74161Form81
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 825000318 (-61039) 42120 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 825000318 1198 28752 (-61039) 42120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-61039) 42120 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x62021c5100801c84800421544489280a080001584210c88530081e8600301032406104424d2c080010020081396031c28441c02000bb250a00400789090960000d000b00850c08518802c20a1024105104d001530099241082a48a0042802104142030b1f804421010072083c804100245450c110044412804074135ca410041002000ed00b028512008806d000a6322a10000423903406201262008b2004980841829801a224031118020a1930d0080010a401d052440044c12604549a0030182400601029023940e0c600b040355c00090100542d0120040b504084085500302041087322c109190110832430222812018100b8c40811009510243451158449001002011141d0984002280567104351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-61039) 42120 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74161Form81

namespace FusedCofactor74161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 825000318) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74161^2) : False := by
  apply PowerfulCofactorCharts.exclude 74161 825000318 273 [(-61039,42120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74161Form81.verified
end FusedCofactor74161

namespace FusedCofactor74177Form121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 824881679 (-44895) 59048 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 824881679 1198 28752 (-44895) 59048 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-44895) 59048 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-44895) 59048 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74177Form121

namespace FusedCofactor74177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 824881679) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74177^2) : False := by
  apply PowerfulCofactorCharts.exclude 74177 824881679 273 [(-44895,59048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74177Form121.verified
end FusedCofactor74177

namespace FusedCofactor74201Form155
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 824703799 (-26151) 69440 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 824703799 1198 28752 (-26151) 69440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26151) 69440 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,7,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26151) 69440 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74201Form155

namespace FusedCofactor74201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 824703799) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74201^2) : False := by
  apply PowerfulCofactorCharts.exclude 74201 824703799 273 [(-26151,69440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74201Form155.verified
end FusedCofactor74201

namespace FusedCofactor74209Form15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 824644528 (-73759) 8160 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 824644528 1198 28752 (-73759) 8160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-73759) 8160 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x640b8c400022a0281c124a40b0010100022004ac448500821063b40410449000c510001a010b1208222c0c082008544a084400910a02e28c008bb804000ca09001003818c139098412048100802281c62047482c1022006804240650104c00c0432200601918104645410c4045026b03206c0000198640040288404545682240b1054022340043a000a12930c0008841100905c3004960030314041142032000e80a0be002c142020628109512424126050b82400208144a0891002002b928b0290018528200c0054853806480a0148009411000011625bc1811180980050390923108041e6d000504802184838d08000149401630189423144508489a20121302850004616b1800470302997bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x41082050a005002000a862c028bec4040031c0030400003068401000818414500400110208a0a40865b2298228088620210080094e0a22228a604846c0097000000012a1485e07940010c0f912215006c2100020089000cc9058c280d6b40182990a0109141d8a0440421042041080008a0c0001b20084001802401c400230a0a46a8946800800822104204ca090000210148202c20408020420084824228804040010ce026481c8ca028705624c014388000702a000120c0010080008114a3014086ca40000000903408804090001806012001812001438b2c001064f0980a2e4032524c16a185049314a4000a440162d9a2380c66ac4402053948282c0000021800010001901908888438b0554223409dc41c24001d3017510041320ee410090090545c08cbd5104000014501018201e91580a8a80c2404e08d4990cc801b606a409130040508404200c42c0404010d000105804a0984c28e600005a240220020890080130310010185e33282c0a0100b004d001402000d4040c587344051501420028100010018c43903638c142daacc4880002c96b243304168201100062040108901f61a702b0088005d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x9010306c841012e00880400000390022050904854209a90410c821020ae3820b0912124aa420080024a0420000040099000000200082220028040004010a028080c458a2a900100000008908000018000064008a1400870923024a42006ca90700e01402d030509002d45282a83030b0302802438a22c01222c0600460000088000080610000080018584205516aa80002038438010e14d00400200002012018163d80002258c1010480200000440200018408108080006060a050306481a8804002000420101104e088204a8aa2c00800000004024010809002500000201800804001800000c00100800c02000005200480840120100000000801a2a8a90208839044040210002001008ac0930605028303000080840810c0002011000002009040418d220000de340c02402000020010059438400e10e020000aab4550210d0c000800004300800008800003100301a22401a228e1200a060686060aa0a515a004850605a0140380704a9b00212920624870801428801300000c0000084880000004004aa28d118080a028401000100a00222080020000004c8010000021029200080212a92424486820e3a820420984104ac8215090485022004e000001008803a404109b0604048000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-73759) 8160 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74209Form15

namespace FusedCofactor74209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 824644528) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74209^2) : False := by
  apply PowerfulCofactorCharts.exclude 74209 824644528 273 [(-73759,8160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74209Form15.verified
end FusedCofactor74209

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table73985 : choices 9248 32 [74017,74161,74177,74201,74209] #[5,61,3,13,0,3,101,11,3,103,5,3,7,43,3,5,13,3,11,7,3,29,0,3,0,5,3,0,0,3,5,19] := by unfold choices; decide +kernel
theorem exclude73985to74241 {b k x y : ℕ} (lo : 73985≤k) (hi : k<74241) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table73985 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor74017.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74017^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤826069997^3*74017^2).trans z)) limit
  · apply FusedCofactor74161.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74161^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤825000319^3*74161^2).trans z)) limit
  · apply FusedCofactor74177.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74177^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤824881680^3*74177^2).trans z)) limit
  · apply FusedCofactor74201.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74201^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤824703800^3*74201^2).trans z)) limit
  · apply FusedCofactor74209.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74209^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤824644529^3*74209^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor74257Form184
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 824289120 (-6545) 73968 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 824289120 1198 28752 (-6545) 73968 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-6545) 73968 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,7,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-6545) 73968 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74257Form184

namespace FusedCofactor74257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 824289120) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74257^2) : False := by
  apply PowerfulCofactorCharts.exclude 74257 824289120 273 [(-6545,73968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74257Form184.verified
end FusedCofactor74257

namespace FusedCofactor74273Form113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 824170736 (-48735) 56048 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 824170736 1198 28752 (-48735) 56048 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-48735) 56048 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-48735) 56048 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74273Form113

namespace FusedCofactor74273Form143
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 824170736 (-33375) 66352 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 824170736 1198 28752 (-33375) 66352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-33375) 66352 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,7,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-33375) 66352 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74273Form143

namespace FusedCofactor74273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 824170736) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74273^2) : False := by
  apply PowerfulCofactorCharts.exclude 74273 824170736 273 [(-48735,56048),(-33375,66352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor74273Form113.verified
  · exact FusedCofactor74273Form143.verified
end FusedCofactor74273

namespace FusedCofactor74297Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 823993240 (-70425) 23672 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 823993240 1198 28752 (-70425) 23672 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-70425) 23672 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,7,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-70425) 23672 1198 28752 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74297Form44

namespace FusedCofactor74297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 823993240) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74297^2) : False := by
  apply PowerfulCofactorCharts.exclude 74297 823993240 273 [(-70425,23672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74297Form44.verified
end FusedCofactor74297

namespace FusedCofactor74353Form72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 823579454 (-63985) 37872 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 823579454 1196 28704 (-63985) 37872 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-63985) 37872 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,6,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-63985) 37872 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74353Form72

namespace FusedCofactor74353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 823579454) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74353^2) : False := by
  apply PowerfulCofactorCharts.exclude 74353 823579454 273 [(-63985,37872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74353Form72.verified
end FusedCofactor74353

namespace FusedCofactor74377Form181
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 823402275 (-8855) 73848 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 823402275 1196 28704 (-8855) 73848 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-8855) 73848 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x85408920001108bc90898a42300c1951a826aa001400a040e04804a0921b02ea90c898004800500002288c00400e051a0416f441844091802086080110a98400c000006122820112021a0e4a1009d498440188018080a661e000bc9080e08000601024810020c2d11001401004208904201e921150d08d421207008cfa4a934a068430199a11406f450442d064a100292ea5c4442c1172840470240004004c08f22080008080f78811a0484a290902c408f7808080008227881900100012071010a7441a1111d2ba4a00429305a110517b01442ccc0610b02964a92f98807024215885854424bc02104882100401400445a182004092040300008380849e8003c3328080c008c0110c95c80429382c20244020a2430000018010ca844008308200c48110c117b4102c50380100188a2000050009000c8984aba06c248290090381028014002ab20ac54c18062128c8849e8844000248815080000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x1286a2aa41010200458b102b16800440510c70406a20c8483c01090e0808122192603a08104c128c0045304a04d012005203b48a024848d4009414401720a6843021204e40002449c831300a050a04c0e8f60292040a8010803405142d202e0022284a314810152f828050ac008403360988c21401003650c090281228105626400110aa2604ca22029134000d40028810c5684040426c34308850808601808380cf0818d8c0713001022818053886061104881c2110d9400d0604689c4040840425040271494202269629701200011200844007dcc180804d02cc06246264102440c260270d242080092038110b98001962881b001c0f40c000608061044088d156acd04802040838419a8046820149802d141039202290280082b0d6120841a26006100513606408417902009a2010c40c808e30562412249040026628584112228680408269a8011c3201005608408b0a26089604692216100d1910916840420061058048e9000e2f000a800140a39000954a843084340042c6a710d080101c098b1002103a54200c30ca00a80101448f3038880c200584096821284c406450244308818e0d0003414685d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-8855) 73848 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74377Form181

namespace FusedCofactor74377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 823402275) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74377^2) : False := by
  apply PowerfulCofactorCharts.exclude 74377 823402275 273 [(-8855,73848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74377Form181.verified
end FusedCofactor74377

namespace FusedCofactor74441Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 822930266 (-23241) 70720 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 822930266 1196 28704 (-23241) 70720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-23241) 70720 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-23241) 70720 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74441Form160

namespace FusedCofactor74441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 822930266) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74441^2) : False := by
  apply PowerfulCofactorCharts.exclude 74441 822930266 273 [(-23241,70720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74441Form160.verified
end FusedCofactor74441

namespace FusedCofactor74449Form168
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 822871312 (-18001) 72240 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 822871312 1196 28704 (-18001) 72240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-18001) 72240 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-18001) 72240 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74449Form168

namespace FusedCofactor74449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 822871312) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74449^2) : False := by
  apply PowerfulCofactorCharts.exclude 74449 822871312 273 [(-18001,72240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74449Form168.verified
end FusedCofactor74449

namespace FusedCofactor74489Form83
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 822576702 (-60711) 43160 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 822576702 1196 28704 (-60711) 43160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-60711) 43160 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,6,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,5,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-60711) 43160 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74489Form83

namespace FusedCofactor74489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 822576702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74489^2) : False := by
  apply PowerfulCofactorCharts.exclude 74489 822576702 273 [(-60711,43160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74489Form83.verified
end FusedCofactor74489

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table74241 : choices 9280 32 [74257,74273,74297,74353,74377,74441,74449,74489] #[3,7,0,3,0,59,3,0,5,3,13,239,3,5,0,3,31,0,3,11,47,3,7,5,3,0,0,3,5,7,3,0] := by unfold choices; decide +kernel
theorem exclude74241to74497 {b k x y : ℕ} (lo : 74241≤k) (hi : k<74497) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table74241 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor74257.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74257^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤824289121^3*74257^2).trans z)) limit
  · apply FusedCofactor74273.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74273^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤824170737^3*74273^2).trans z)) limit
  · apply FusedCofactor74297.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74297^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤823993241^3*74297^2).trans z)) limit
  · apply FusedCofactor74353.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74353^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤823579455^3*74353^2).trans z)) limit
  · apply FusedCofactor74377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤823402276^3*74377^2).trans z)) limit
  · apply FusedCofactor74441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤822930267^3*74441^2).trans z)) limit
  · apply FusedCofactor74449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤822871313^3*74449^2).trans z)) limit
  · apply FusedCofactor74489.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74489^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤822576703^3*74489^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor74521Form80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 822341204 (-61721) 41760 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 822341204 1196 28704 (-61721) 41760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-61721) 41760 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x320ef6a000a84906020a90122210048af18c0102c8648a0998a18a0869480627905a349120614a80040880421485129c111624a2001d284800c101423b028825b81101450424040144400209250036000cb0038c012b81715c00000c8c022441200848648080886f10880468d0e0438c41ab42482920e944c1b1331008000c800107020a3416047e32815c000f04e8c820d704005552b22051883a262805a18b02872808800c142a00280c19002050124145801430392c7408d4c58d9402c0814c658810960d42a21096092c029e92000e842381de5200054700510300508490048000c306a9c0802808000016020808000295882000560284c022203e2540a889647a9000412c0d71439041040a68000018c21420402014124212211013000020209430083090246001ede24811a11880240a038000046117800000c2080080084586e01d86490b30243101181511408366b808020444918052098d306ae0446020092570c27808a62c88014100640202648f058408c4a451124420002880421e0583dc4424100002000ac2226c01046408480870081401c2080200c864d354dc80414000a81c8810110025d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x1206045010a02080000400d49260012108a02004a800450430c001a18440005401208080400d2120482080446030080400c2040c4250010010010a91a48110002003885144219040311020204500185048012a000014010b41024240c8183006800024080248501201c0100141440000d0502983040011440010d08400008082125a111128400064280002150280004b0a00850c04220a102000f80110060184080007468002012200044000278889822804005822100c002040386450202040403100a08000f08111050041125000024010288207180240704282240020280132230021400142006226400a02001220a10701200c70208a04012000052441005044408780008280460101020205130e0102001804220d00100a20c888f20001100022402000b170000810c03004400f80020428221018508028690000a05420000a1300010a44442d2420808000108584001144001060ca050580001141400401c02405092008120000b0060c098121204168401400002a4009050c0051020204460104c2114508e00200044092c4a8400400400521181021801008060311008209024258010080824015000110c2c001861051000a9002028842400324958010000082028405103024000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x182aa10000034034c21d80110800962c05a44d4005d18a60001110082212147250100c04298630225411738528020208400c80ca025da34002022110202b110d1042c6251809c0441200458213224583100430007440401851880b411850014401041d09ce01290054ce702201410b019c10028083405438002190314500a40302c1408046480e0490824b0010009826c009168c00510c801032108b0050b0c206c2910886000f83050010919481d0800000297300554404801c35106422222000918411102601a140101048122a001922186d140138004240c0401ab8440145a00c14c05908b818a0800668128c16201002880000c78085101691ad3812422001452c090085e0ea005a20086b0c004012410007c900560030cc216124900964a03400090460c10b884316200800040220225681130a185258200060c24c1823d058001cc01002d02a410819801040831100809046b0a82cc3242455221400c0a82b09122a00310259712346010c82000b0250228900090b174402808a420c1e892c0051038424141206124809214a220066610a21704000d2112088948200930a40e190b03cc4200602381c600464014c581a0204d1d10480044162c42018018222050da00c280044310854944000298008be1700070250662180814285001610689608d02892040620c2a0321082460143030004d11151000001b1c90b064080242a204851a14260103880a25950055012218688200019402822900466c400501a41005388c0141c80000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-61721) 41760 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74521Form80

namespace FusedCofactor74521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 822341204) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74521^2) : False := by
  apply PowerfulCofactorCharts.exclude 74521 822341204 273 [(-61721,41760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74521Form80.verified
end FusedCofactor74521

namespace FusedCofactor74561Form95
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 822047068 (-56511) 48640 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 822047068 1196 28704 (-56511) 48640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-56511) 48640 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0xfb0d381580440022000c4080211204b59219820b410085b55989100005800c621c81b1c60aa02840050200026a02062c39a202816009a002804000c2f199416050081201002606200200002d1201100104b00941309851cc1602020086800080080a10808401886400db035204898184809c11a93218c100f48ac054542a208000028a0200480482a2e0465eea20082641dc820ee20e12000e9809087160aa8446810008000c80c84449050580000043000633562201029c80148802c5b34470b50c282498a520130145c8064a4980a1c59600083278300c02400302400481a044020480002810d94800000000804000408a518000e054000241814382b12600a1c4219c04c903919402412114402020005840810040840150480001080a41001001044208409811850523544a3410800300480388000045060000d9000880842084082114c8500848a0ec520b18501ad68030080010044800664181f22442a00d84950a42f03ca00088d8012e00000004a705111145302450110c40420100050520432d914c10828a008002204100183420080040c808006380060801000543160145f60821040a1400a005d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-56511) 48640 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74561Form95

namespace FusedCofactor74561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 822047068) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74561^2) : False := by
  apply PowerfulCofactorCharts.exclude 74561 822047068 274 [(-56511,48640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74561Form95.verified
end FusedCofactor74561

namespace FusedCofactor74593Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 821811949 (-74465) 4368 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 821811949 1196 28704 (-74465) 4368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-74465) 4368 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x929d2000022668288408080425520620301a2132c10081a21823034011428c247808340808a210710442020250360280b14a0081212825020058044a99c004409804ae01a0060c080204340d4281102000f1000520cc08415200360286001810086e2280020288243cb002c01080c944008831452c208000c087833130a6a0880a021022000b4017a2a084800801c30089dc0605518200914c880a04204c8880c1b144080c04204c504005038c8100c210842834282800ae003400c68618c5000c06882212312c125044080d1611428001c4354012c882c8024003328004c0c85458040008283241080090a06000f140000a41a000e14c00416802611200800383d4269885010120530440111c0031601059488080820482500800458002d449091144020000d8820015a5844612060043020c82c8031040a6410049001a80859014080800844008d3602990149902069228300901580108424603115420d4802820855090423c04c00a08c53a01000022602500426d002c5881ae4000002800452003c8286058844830e0022042040826221806044888020b000a5900008a4b1d0c4104082044161e200205d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-74465) 4368 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74593Form8

namespace FusedCofactor74593Form177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 821811949 (-11935) 73632 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 821811949 1196 28704 (-11935) 73632 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-11935) 73632 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,5,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-11935) 73632 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74593Form177

namespace FusedCofactor74593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 821811949) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74593^2) : False := by
  apply PowerfulCofactorCharts.exclude 74593 821811949 274 [(-74465,4368),(-11935,73632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor74593Form8.verified
  · exact FusedCofactor74593Form177.verified
end FusedCofactor74593

namespace FusedCofactor74609Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 821694452 (-73359) 13600 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 821694452 1196 28704 (-73359) 13600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-73359) 13600 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,6,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x1286a2aa41010200458b102b16800440510c70406a20c8483c01090e0808122192603a08104c128c0045304a04d012005203b48a024848d4009414401720a6843021204e40002449c831300a050a04c0e8f60292040a8010803405142d202e0022284a314810152f828050ac008403360988c21401003650c090281228105626400110aa2604ca22029134000d40028810c5684040426c34308850808601808380cf0818d8c0713001022818053886061104881c2110d9400d0604689c4040840425040271494202269629701200011200844007dcc180804d02cc06246264102440c260270d242080092038110b98001962881b001c0f40c000608061044088d156acd04802040838419a8046820149802d141039202290280082b0d6120841a26006100513606408417902009a2010c40c808e30562412249040026628584112228680408269a8011c3201005608408b0a26089604692216100d1910916840420061058048e9000e2f000a800140a39000954a843084340042c6a710d080101c098b1002103a54200c30ca00a80101448f3038880c200584096821284c406450244308818e0d0003414685d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0x9010306c841012e00880400000390022050904854209a90410c821020ae3820b0912124aa420080024a0420000040099000000200082220028040004010a028080c458a2a900100000008908000018000064008a1400870923024a42006ca90700e01402d030509002d45282a83030b0302802438a22c01222c0600460000088000080610000080018584205516aa80002038438010e14d00400200002012018163d80002258c1010480200000440200018408108080006060a050306481a8804002000420101104e088204a8aa2c00800000004024010809002500000201800804001800000c00100800c02000005200480840120100000000801a2a8a90208839044040210002001008ac0930605028303000080840810c0002011000002009040418d220000de340c02402000020010059438400e10e020000aab4550210d0c000800004300800008800003100301a22401a228e1200a060686060aa0a515a004850605a0140380704a9b00212920624870801428801300000c0000084880000004004aa28d118080a028401000100a00222080020000004c8010000021029200080212a92424486820e3a820420984104ac8215090485022004e000001008803a404109b0604048000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-73359) 13600 1196 28704 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74609Form25

namespace FusedCofactor74609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 821694452) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74609^2) : False := by
  apply PowerfulCofactorCharts.exclude 74609 821694452 274 [(-73359,13600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74609Form25.verified
end FusedCofactor74609

namespace FusedCofactor74713Form27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 820931746 (-73255) 14688 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 820931746 1194 28656 (-73255) 14688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-73255) 14688 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-73255) 14688 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74713Form27

namespace FusedCofactor74713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 820931746) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74713^2) : False := by
  apply PowerfulCofactorCharts.exclude 74713 820931746 274 [(-73255,14688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74713Form27.verified
end FusedCofactor74713

namespace FusedCofactor74729Form115
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 820814564 (-48279) 57040 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 820814564 1194 28656 (-48279) 57040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-48279) 57040 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x1018402350003429800139a43880220a101a50442a0a20941ac4001074240222150402e0980094d80821a02064420c60e300098014450a30406180815120601b005480c011328e00928140061c8289330041340a240501212240c021438c260810694005420114c4429480881202045aa040f00b06de2b848),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-48279) 57040 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74729Form115

namespace FusedCofactor74729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 820814564) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74729^2) : False := by
  apply PowerfulCofactorCharts.exclude 74729 820814564 274 [(-48279,57040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74729Form115.verified
end FusedCofactor74729

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table74497 : choices 9312 32 [74521,74561,74593,74609,74713,74729] #[23,3,269,0,3,19,5,3,0,11,3,5,0,3,0,29,3,13,7,3,11,5,3,23,19,3,5,0,3,0,13,3] := by unfold choices; decide +kernel
theorem exclude74497to74753 {b k x y : ℕ} (lo : 74497≤k) (hi : k<74753) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table74497 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor74521.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74521^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤822341205^3*74521^2).trans z)) limit
  · apply FusedCofactor74561.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74561^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤822047069^3*74561^2).trans z)) limit
  · apply FusedCofactor74593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤821811950^3*74593^2).trans z)) limit
  · apply FusedCofactor74609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤821694453^3*74609^2).trans z)) limit
  · apply FusedCofactor74713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤820931747^3*74713^2).trans z)) limit
  · apply FusedCofactor74729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤820814565^3*74729^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor74761Form131
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 820580325 (-40439) 62880 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 820580325 1194 28656 (-40439) 62880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-40439) 62880 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,6,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-40439) 62880 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74761Form131

namespace FusedCofactor74761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 820580325) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74761^2) : False := by
  apply PowerfulCofactorCharts.exclude 74761 820580325 274 [(-40439,62880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74761Form131.verified
end FusedCofactor74761

namespace FusedCofactor74857Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 819878609 (-21065) 71832 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 819878609 1194 28656 (-21065) 71832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-21065) 71832 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,6,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-21065) 71832 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74857Form164

namespace FusedCofactor74857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 819878609) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74857^2) : False := by
  apply PowerfulCofactorCharts.exclude 74857 819878609 274 [(-21065,71832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74857Form164.verified
end FusedCofactor74857

namespace FusedCofactor74873Form173
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 819761802 (-15015) 73352 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 819761802 1194 28656 (-15015) 73352 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-15015) 73352 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,6,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x4c08407014220145c42113114402843004226680020044e001281140402000022458848605450851a44842882b0200000d1520490740814119606a004400d026024241606006049b488330025da0098314004508443580000a51c08010bae0520b10272022035808c0140a00329086040100034019500d00408100324900e18509470a02800d209084092020421060448224809040861940200811003080341802809100d807e022194407814128690528218280114200187600040408011c221a00012285004002821210354040031882814040883c0c048347c0800f26801094c00493a94a522100c0036040a9da99064004930102b1540a448040110b2280212c5058002006004553840a0814148a40332308d382084808278a0d3001a512652a8201611420208101a0800668300e024a0f4114a040a31f02106310462411803b088e008226023c440010100028d00880e01980601921318b6108480004c04144a40820080a242232104c001b1921902000274301088228a83270018506048100001ca1a0934208823488232890042123530393610c100022961ba00180c0234102a200208400b550bb800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-15015) 73352 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74873Form173

namespace FusedCofactor74873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 819761802) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74873^2) : False := by
  apply PowerfulCofactorCharts.exclude 74873 819761802 274 [(-15015,73352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74873Form173.verified
end FusedCofactor74873

namespace FusedCofactor74897Form191
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 819586669 (-1935) 74872 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 819586669 1194 28656 (-1935) 74872 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1935) 74872 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,7,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,6,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1935) 74872 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74897Form191

namespace FusedCofactor74897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 819586669) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74897^2) : False := by
  apply PowerfulCofactorCharts.exclude 74897 819586669 274 [(-1935,74872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74897Form191.verified
end FusedCofactor74897

namespace FusedCofactor74929Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 819353305 (-74129) 10920 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 819353305 1194 28656 (-74129) 10920 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-74129) 10920 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,7,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,6,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x300a389027802580024ea54400f912580a020c3b6208880000810c408e1208a05563010e0d60081246060070256515c08008862698280800602b010282005088298c8a42c40080041004980c807400d31c0a00008801b222021c8a08958951405c201c11700a420a20e04062048404400e4002628002464a0103530108846024022499008012004368584044300e12320d4c000820b00128232421123804a88295b8002241900a5000c00000a282424200a0d5000140002421d8e064050800882229130110a811d4a08102500403152202443a144160d21442083008140c080c800000f018020a56300000c81002010c2004901698c682800c22000c4a0102484012182502002002a41041c3000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-74129) 10920 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74929Form20

namespace FusedCofactor74929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 819353305) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74929^2) : False := by
  apply PowerfulCofactorCharts.exclude 74929 819353305 274 [(-74129,10920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor74929Form20.verified
end FusedCofactor74929

namespace FusedCofactor74953Form107
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 819178391 (-52055) 53928 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 819178391 1194 28656 (-52055) 53928 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-52055) 53928 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0xf54006380140a57b110008a48024906545080c41115653d194000280024904a088c18f0d08002483980c088da18821e070710810551036110000405286004220430612810e42023c02822401502592042a0b2c10012010468a250a060420a38214120ae81d42015801a32050008680191810005141590802434845000190642140202034880623005803e09072121008092ee20060758000488126cc00853110806334120640523082005865001800858010049041236404e0419035002604300808844874026291128500180844089f11004aa1682204a80c405240a3100200201c10924014109c0890006008950c10319438860080c1082400191210a080201c9009008640815082420040a07000000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-52055) 53928 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74953Form107

namespace FusedCofactor74953Form172
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 819178391 (-15785) 73272 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 819178391 1194 28656 (-15785) 73272 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-15785) 73272 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,7,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,6,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x180c280148c0b03200890188c01c6400593000a2c05040545010c0d117298040042002482c3102981580062751490010108710440c48081022a310a00054005b8b003a5081a00c294825020041904621c014010617409104de000811208024c904891b8a2000182b0800482a8c021280c8800580a160c908303d00604d88018081524112111500194410108c90a050440a33040032840f0680288409540010844b48441530101a48c40230183901390201041484892801c220003c90c2091901830970000160e051002428a5820416081c41005a00211d406c096200501428d10044b5883a3ee52),
      (47,1,5,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x1664400004b949012a9080404084500834c84580c046a200b03106116050102c101e24314101010882382114100528d01406c0a80680102905212120190220039952010040c1801601d0004088142b02c2a0840cc1280023c8180061406c00484501000511d8403010803400d3c2410d28a3044008a50c8cc1e103000101102101404415901210545e802d00180ee44030e0041011328900418aa2360c0444c8108120a320420301022210c0204c702800750014142c1421028c61858c00b00348c48441160300a21a2c04088292134802ac2380014005330009004d04000201a2a130320142400420930505825000028f0006005a0800ca1c0012bc1c00100488643281202028465908068c003888022104810404044a6822b4001a200100a6c0001008a22424486221a5a80041004d04c1030801800920082650208c04040a02684056099406cb10022100305125810264a00624210801a8090105004ac10aa23003203c42090aa110000201728c4143400b64200a4064050000009d60469a061413c004a2010811001c304884220601844641020026940034100444208230b8d25100010011e1a08810422b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x52462e84ad9139c119841d29440e534cd540c0e4c5cd898070d2bf81f2215062e59c1078b4cc103483b317060e46a1751fa0420064101a63016ca94e21407c4b41dd58c0cb7205068912821716213665824aa4807b344324fb404343d26d94575d00482ac3b1a392d0a0e7c02cec10ab489d3157980a0081f5f90c00f8069929a4601353201b9623924e6e812728c3384ac32828c7399e2446a69a4111691c101aadc28841a785b013cd4a1a20e81a33804103bb84e841537948c4c26d41246001022e9a339e555688094b6c2dc04c0c052a88f8c4c81435042ae407ca2298d94284061677343010a14d8ca229f013aa10561409918f88aa50181901da1b694808b5553ce62cba20400312415b2191894f65410b90eee04100e62c0b822c2959e406d0f2c108a1daac041c4b44412cb2b1123cce718a0a61a90e618a7240bb3924e234ec0265640312ca4cb00f80184fd7c080280cf5465c896a841b9a01f38285a4e2c6e1aa09005d7514db25e161016f9261166f0092a920d33642347420a448b0502769818d5dc1691f0142394a9b40632c0413002102fc5742b138307466e0960419968f041cd3a3054227c0fea58700c8d9d193818155996538114a5c10cc41ce44da90ba31250000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-15785) 73272 1194 28656 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor74953Form172

namespace FusedCofactor74953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 819178391) (cop : x.Coprime y) (eq : x^4+y^4=b^3*74953^2) : False := by
  apply PowerfulCofactorCharts.exclude 74953 819178391 274 [(-52055,53928),(-15785,73272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor74953Form107.verified
  · exact FusedCofactor74953Form172.verified
end FusedCofactor74953

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table74753 : choices 9344 32 [74761,74857,74873,74897,74929,74953] #[7,0,3,37,5,3,131,7,3,5,11,3,29,0,3,0,103,3,0,5,3,7,0,3,5,0,3,61,7,3,19,179] := by unfold choices; decide +kernel
theorem exclude74753to75009 {b k x y : ℕ} (lo : 74753≤k) (hi : k<75009) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table74753 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor74761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤820580326^3*74761^2).trans z)) limit
  · apply FusedCofactor74857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤819878610^3*74857^2).trans z)) limit
  · apply FusedCofactor74873.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74873^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤819761803^3*74873^2).trans z)) limit
  · apply FusedCofactor74897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤819586670^3*74897^2).trans z)) limit
  · apply FusedCofactor74929.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74929^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤819353306^3*74929^2).trans z)) limit
  · apply FusedCofactor74953.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (74953^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤819178392^3*74953^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt72961:k<73217
  · exact exclude72961to73217 (by omega) (by omega) pr co eq lim
  by_cases lt73217:k<73473
  · exact exclude73217to73473 (by omega) (by omega) pr co eq lim
  by_cases lt73473:k<73729
  · exact exclude73473to73729 (by omega) (by omega) pr co eq lim
  by_cases lt73729:k<73985
  · exact exclude73729to73985 (by omega) (by omega) pr co eq lim
  by_cases lt73985:k<74241
  · exact exclude73985to74241 (by omega) (by omega) pr co eq lim
  by_cases lt74241:k<74497
  · exact exclude74241to74497 (by omega) (by omega) pr co eq lim
  by_cases lt74497:k<74753
  · exact exclude74497to74753 (by omega) (by omega) pr co eq lim
  exact exclude74753to75009 (by omega) (by omega) pr co eq lim
