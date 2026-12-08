import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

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


namespace FusedCofactor113417Form181
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621516120 (-47895) 102808 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 621516120 1040 24960 (-47895) 102808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-47895) 102808 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xc402180e50b0002a59c80004110047220a5808641141500002358310090b834020a844a4006418584101ac1089811000c7060288a006986020c48122a0432a00d80132200c08149007104e1800a200cc91009140b22448480a70a100c0081064350a800a542232880204404a655a204003403c08121d47b6),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,5,3,0x4351b2753df,0x11cd4028800432170511008010012443511458481152011020463a0103009028881849821101312106899c21040818015420420415a04009016854010120007558041a00c60e05388128100c0048301800b25440c9064400449417004a100020161930a080311180488b0032830420324009a2008c9008c0581388400010a898ca0016c02200914281a016e000801040104a75905c0402904440110614544801040278209c0101084403f1a1808504108028400a24a82104932019500164114104810a08680231420614201a00160000d212123c00400a149ba000807044287180d39020080100020696484410c0498101800c2f020194226108435000020a029224455084002427002011470808c7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-47895) 102808 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113417Form181

namespace FusedCofactor113417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 621516120) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113417^2) : False := by
  apply PowerfulCofactorCharts.exclude 113417 621516120 337 [(-47895,102808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113417Form181.verified
end FusedCofactor113417

namespace FusedCofactor113441Form145
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621428456 (-71391) 88160 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 621428456 1040 24960 (-71391) 88160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-71391) 88160 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0xc49140800a4007010412318800a600c23100800970281a0c184194a3e004028024694aa080a6200218a80422000e3942260024004a0d82342ba00ae901058ac4002180a24c8201c4c94a9248e460040024480a2242d93a2424440003a0647040120024d41120c04140cd1400c8589c2cc0273e20400830c026204404cf46328090eb00483365022020c29600283425000821488237092586723504000801854101608082f802e0244c28228e486a6120d469d002350100412b2100a8028aad8231892150012082bc095024216c91009018c0075000831c800787109b020a821a0503a701c86fa52000c15881119870868024a0700580cc074210c4c6a029270553088442268e12aa056c78a0890000000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-71391) 88160 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113441Form145

namespace FusedCofactor113441Form200
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621428456 (-33441) 108400 := by
  let classes : List (ℤ × ℤ) := [(1,16), (1,28), (4,7), (4,31), (16,7), (16,31), (25,16), (25,28)]
  refine @PowerfulCofactorCharts.empty_grid 621428456 1040 24960 (-33441) 108400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-33441) 108400 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-33441) 108400 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113441Form200

namespace FusedCofactor113441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 621428456) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113441^2) : False := by
  apply PowerfulCofactorCharts.exclude 113441 621428456 337 [(-71391,88160),(-33441,108400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor113441Form145.verified
  · exact FusedCofactor113441Form200.verified
end FusedCofactor113441

namespace FusedCofactor113489Form208
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621253223 (-26961) 110240 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 621253223 1040 24960 (-26961) 110240 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-26961) 110240 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-26961) 110240 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113489Form208

namespace FusedCofactor113489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 621253223) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113489^2) : False := by
  apply PowerfulCofactorCharts.exclude 113489 621253223 337 [(-26961,110240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113489Form208.verified
end FusedCofactor113489

namespace FusedCofactor113497Form219
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621224029 (-17575) 112128 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 621224029 1040 24960 (-17575) 112128 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-17575) 112128 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x801c6002af044002237a940a2a60924012529aa2208c0420014000298b860c441482499c1240010b0f04616c440c0608108e0e0784000221b022a044200614a0209c20521830a02441403c4001508126902aa0804800834c08181429145b50482841c506006a010ae058161000a04c40a2800206260212c240109aca1098260002460112c040408241f006803374901008484c0006b81801121003364811320b3180422320410c4a026004006002986848209200801a026081c809b2100c206400a91900b848844901800a14888480223e4408b0152044168540231409280824908380400402440e420a000830a910060004018470a63c8980024108224e010041420a8102610090381408010904000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-17575) 112128 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113497Form219

namespace FusedCofactor113497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 621224029) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113497^2) : False := by
  apply PowerfulCofactorCharts.exclude 113497 621224029 337 [(-17575,112128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113497Form219.verified
end FusedCofactor113497

namespace FusedCofactor113513Form77
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621165652 (-101655) 50512 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 621165652 1040 24960 (-101655) 50512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-101655) 50512 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x3a400915846420914061031808046162820e20511220e068e080168a201a010a40a228821840837041820680848120d55010212560b0043889085aa0001342a10200954510d0086c1041c96f006002118412108ac07842022422350000892d6100888026c64ca014440890740902081c70a5040c420400b2209311818156940023284082450c060150543415940a402104b48106a0000e04c0090c880020ce7080060440cf112100c8289845000d40ac0899401390010742062044940190324a06e200f0340008880039047a40a4012702030b610400e00b26560804804892340a00000000000),
      (47,1,5,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-101655) 50512 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113513Form77

namespace FusedCofactor113513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 621165652) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113513^2) : False := by
  apply PowerfulCofactorCharts.exclude 113513 621165652 337 [(-101655,50512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113513Form77.verified
end FusedCofactor113513

namespace FusedCofactor113537Form161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 621078112 (-61695) 95312 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 621078112 1040 24960 (-61695) 95312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-61695) 95312 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0xb665120504c401230a000002430210a9d0580688414285a510910c116418082a1815a0d049800b40020a00444202204c348662a320011042050120a0b18201675102034000a30000438000040a1507000ca00541e1a85112060002640a480040080348848140407200990600838b818420b2552900954988c5ca80001c23200000014219100814409ee147021b2c2c0441e8020c003a13200e8aa11009406ec842852020a0080261404819c0802040600017b01404050499828ca003d492144261c400609827223208670402c20b90a985ac00804158010d054802480004061142200482040110c120820404125040008208d00010e010809c00205d2031320088e4218d24400d471402c400102a0022204080802444045840ec0200001140240021101a2a0008084025236e0a6420510300030109000921002200494204840400080e641c980a4a408268100918358b13c0200202114408800d0185e040608a8c14870066c00ca2250480002b50c00041060b2130479024001148408c20c0080730031584ce01800b008480400c20080028460940400c80c128000c0420410312d25166088800cb048000422b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-61695) 95312 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113537Form161

namespace FusedCofactor113537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 621078112) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113537^2) : False := by
  apply PowerfulCofactorCharts.exclude 113537 621078112 337 [(-61695,95312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113537Form161.verified
end FusedCofactor113537

namespace FusedCofactor113569Form175
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620961441 (-52319) 100800 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (12,1), (12,25), (15,4), (15,16), (23,0), (23,4), (23,16), (23,36), (32,1), (32,9), (32,25), (32,33), (39,4), (39,16), (44,1), (44,9), (44,25), (44,33), (47,0), (47,4), (47,16), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 620961441 1040 24960 (-52319) 100800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-52319) 100800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,5,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x52462e84ad9139c119841d29440e534cd540c0e4c5cd898070d2bf81f2215062e59c1078b4cc103483b317060e46a1751fa0420064101a63016ca94e21407c4b41dd58c0cb7205068912821716213665824aa4807b344324fb404343d26d94575d00482ac3b1a392d0a0e7c02cec10ab489d3157980a0081f5f90c00f8069929a4601353201b9623924e6e812728c3384ac32828c7399e2446a69a4111691c101aadc28841a785b013cd4a1a20e81a33804103bb84e841537948c4c26d41246001022e9a339e555688094b6c2dc04c0c052a88f8c4c81435042ae407ca2298d94284061677343010a14d8ca229f013aa10561409918f88aa50181901da1b694808b5553ce62cba20400312415b2191894f65410b90eee04100e62c0b822c2959e406d0f2c108a1daac041c4b44412cb2b1123cce718a0a61a90e618a7240bb3924e234ec0265640312ca4cb00f80184fd7c080280cf5465c896a841b9a01f38285a4e2c6e1aa09005d7514db25e161016f9261166f0092a920d33642347420a448b0502769818d5dc1691f0142394a9b40632c0413002102fc5742b138307466e0960419968f041cd3a3054227c0fea58700c8d9d193818155996538114a5c10cc41ce44da90ba31250000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x1182842300104040082a330804a151ca09609016108059cc1521080310c0009850200110024458da4bc483112001144280030001c0a768045d4214ae0430b05040710a401041080911048e0215501000080126404528a06a8a66080c013a0880524f0244e0dca0834c0101c320ac012000310002a1200c96540500208000008b02081004a84404c0182405000840a01050c14800ed03ab0001123800a1820142406422a748470c20080210804809614204024102884a0008a0cc08100104882108c040114001260d0000806210a60800482000063b200240012804c42c03a5200926a202808068895bc6c0225404901a00880030fa0e0c01080d6202c99a814239a8100072d81310c0a8210240890420580001432004a1e1083071448d006024089c6040020600680063a04001010001110d10c140020a8c0004ea41509334820088841000034610200f2103010100494196806a0443514120b4514014b1290311a82060c006fc3081a405014cb2d48090446d000c40e4b189218c000c9114c36c100020b08211111804a403c017547228080000e818210212020940890cc18b641308209c4216a100254662910133c838108864671584622b70200018020ba001020148001280000418903422d03160200002012089212e88209a380a23e1c1040111a0326401c012340a08401008e008081900140108c23205382a1a60050281000022900047c30800c83e16264488206000821002d015081404210064025011340c12b903708140359c281ba27ebc652),
      (71,37,4,3,0x1164729716b1d977f,0xac10200ce1104a38d644d081082602a078d82183e2127480898c161a105322400ba068a02b230b94888411544a8c21402574a429048439002220418095201c014423a2110f2426040888856a48b934842024650c0580cdc918004610c3c241600088cec8720c0330800c29240082108091030d001805e100208c86040114908e2951851911035080813a920c074eb8604001008430415222182062e0c2c8311bd000560e23700022700ca004383cb920d0a8404408d611422000a80208109e010050250046002c08300566404052d6d06015042853430114158382c061346104308080428429801824e0c267142a031002016028315e0108020309cc2201490dd2608981b04980e0d484c008008a3911009026a225930068004a892e0053200496004c0a1045601c02900800898089006590002211910e042c036824029484e49d148aa01184e01247538a80001116025e86054088425000907002a872e482003885620109904080a498980240908812120040513008b6082016421d355e4000840048810249d801354055c0e21c00e0029014088a0e58000106240500a02043a810009984591671089624c9507104288b601512a50229011a0193c820b600858000550420140902300d0260a04a0480508010b400550a0bc08c1276005284900a1008423808c04c02808caa01148024402d241124006006877e04008d20c178f886081400c41e1223000904a0406b4029cd201864d0880004060300f2308080c00020c0460f03021628240408408a64040419632520823e00831502060a6410108a00110d2c002210c11164020b106022080090113400017020a440413045215a014800004043020094b1c180000000000000000000),
      (73,35,4,3,0x1eb22c742790b8d135f,0x200044865824403018a102080804069005a405080900a64000548c19004a21801008b208040a011894202800c01a0c40100018c82039000024000123ad09002450c00024338300700000041514390880b0100600132000407810448c016208044011206051a03c24020042a0800920080841284114101202a22984208000024ac4040228891000101686e01680000a81040000b012188408081409a08020240066c044811480c88040060080c6800d000aa041c10808304000806018052430581c0000c583001a000ae02b0000000829121a40510803760124000114000040921900038e926108009088108400a8020808364420054403002111010110520c310140022800015a0071348480040001811098850a00c208800128151005372000c5180000046440200811e80081080031402041885030a380a040614002c110110a1a280108092400880124808400a2c28440441a00143010280e2060508c1020146000840800bc4080201131020000c518002765004440a400088218028508c8440c0001000909647002d40000a2001404618250440404442006111500211360808200a001084088480084324f8e0004c24810000144000124037600845012c244a080000006a03a0002c0060d180001c0d0612500c0300800106080841c102a8005801b18080300100898094409101b3001202008288140808108c240680201040a80000b403b0a4040004488a201011a92000008210ca22a0240414410a410808024a0082a10020121e02c403024401100823401891040f010002640030440680884e1454100000070060e6120001850200485ae240001200084e02098c000401182801800a02148c4028120826880400c229004c18950001328048085012d004b010080820428c0601120d30910002014dd38bd86f472eca0),
      (79,28,4,3,0x130b409e755186fd2f37,0x43408490c921010b822092059000c032e10252405102002005479958080043862a11c1020882580236d00022236440a81008990ba0a488a00420000260812006b808008e220090074034244609a151b00226c205093000122a068f1c59002220048403861890040a260a044a00606341004d460044104100269080e84047a60222a414204001242a0216089421401219016019020208490a0035b2008d909030ac0121022a00c501c52082840414508602300160a61402230c20cc440216425501583149001c3e20a040840060c07027421e016241080832000c21d420100561008568289c0a14051809008018e808a8000a91042849522108000c1ee30a4002508228d02400605418150404c61803320402108a11016488003041e0e08000e0c1108e0110a081062552ac7600a000204180028ca2c21041206ca08082095000068026150238c10207224450280984048000196a8243a420020950990c80600e4012028a9446108004028aa802020203942846142938081e08600580280090d0281088a403949824911100010401a220d0003b5c015805540e006c001a80414841e20b50810240020c1590240174028314041928035303124420202800588e01d11024088b202840120421061845185084e041708044211000b004d01524a018260120aa74c080484660082088c248400408621e0439038e2e0380620800005209c968404020000c208e47004a040cc851a004988041e50c04083c2e000090920018501601c0202704802791c4120058092003810801be106a4020000324086088660830004c0000d48072012100c05e020d30810118981c10802611110446501d14a00060104120200842124b4c0804c2504e2c72042101200253061888208625126004024b1188800202b0c202670089b220620048588102240035a40c101424a5240212080a040a124802a20803411446404004421132849000849a41112a494100d24002349150ad450080b01408084c41123036232040020001058808b828542402480e008c0225c3b00460000a2e60410130040e2083740040348028914220130b409e755186fd2f36),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x100c6448108909134e4100d3c4008300080400920a9402c103d2158840540a070862a00611480350854081840188034101821128502458092c044210008228508e224014522047206200112582113188412020215960814418a60983100131868ca480160004842a79304015261308020041a04b4346008c88387180000405908a0600451908086002028600100184a34a48780003204c604028812183d1402410020b92045842801b6400150826704d001c041280400e12220062c00a0101220c40418760107008824192002164008a20051012e2226881e00e00104888a994604210200880c43890b090cc0a3100014000c0380580a941303180e018612480820311b207e2434020010d21088908a14e1203d485042240008263c12c0014023118695400249085611224486205029111280058a262c2220c08091601862d5700040e48a044008520094018269a0702d00085480058304008a8401842c048500c80568201620888011a2014800527095e010914004c144212c0dc012968024808681b0821945050015a005044c04240c12010a023038871c4831800a1303004ad4410aa101908a08482c01008200ac1008a21099858010420e24080150091511449081f00800ba0240404b2a01a0024402029542408082e68808042100881a0004490818201f8016a040ba4101105448011d002282107b4f08008462208aa410200008081c491a01a212400831a9954804802008120c080416118c74182041c0880002055a04200326200004013700aa820882780cc200e000007f0a0002a82007420024025080448421a532021000444440203d34b00001200c040000f03b40b944908202045b91080420028008e8f0431100081001c12d710b407090071001200042888c1244960450050b610300004931907066d014210010312804a0d10f198090106101d00862224200290108400d30430180a029a6ad0180600220601541990a00186a42540c09320150900822e30119003238081c41840005301842031082085d50000422d00243408824250800b0052006682a3006010200482048c90272008066685004837032c4002620a309040800204995422300164080b323840204d6480880c08895088148248000121541941a402019108000428906860421020e923870348021b240102406404080100b6800000000000000000000),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0x404281006021d00480d59804a88401182040288da0a14a2445a21022100820a141400c1112302428a24072019800c401024830c0452920c61181042406512300c8018807200c38900de8842010040220360248404b834001a4108900c302463528090012528028140c088260830438448e8894c18640800a00010d80c25280402c210400a52a0065281817440000900e9028af612008160150904008c028823c14068054005064000923a003cd000104b20c536010122c8148549008000a42989260003481400186081a41900a0a0383080214e461120a013002c40816a0050840c848130d10c141200e0c103510103244140050842012009102b1985138001416780214810c4110220c82fa8900120022020868cc009908000504413080502a65d252424c0a1082a8810000c08b10119dc520c10800102052e0d01020a88c055800101e2001189801015c804e080400102899c005e4312224288000104181592282017d0159505010201814e0420904c9650888608041211410300440014904212633043140138c2110d8104105a00a0983823300088000601a58521002f1068070400211883c0000a4b022803042445741040728484120118a2241401020e1120600085d0590a184689084281498049200414c0010106a080c90282c0b57821c0840894440488060003008901114881081c20f4681a0a0498082b04040019c10024900c940a10848b108284d05d0800302443820421412228c40241090a7010417511210600a2069280001608c420010700b047a004250d2c03000088006620e0ca2802d041040d844218e40046106632421049400110068414424100830888534990082103940c020405054d407f4020a24d40c10400008a02224613d001cc8a0400100839009d40400c8c40023c04000d50188a82040583a502040008418251dcc40468818000408aa0842819212525d32a05008641105000084cc0198b08202200240048af8098220441184094200f3414000e450cc6a044802402188500141126040456041838024141845864090981085002b40811a006402824431294200860e0282804c12c08b0c00140960003248ca1280008049509409a24040365182690400059e002e248000305001500b0141e208a018801048540340802437a8a04b804800011740c0a53002a528010421a0100a52180d9400028008130c19488b8910e106083208818140a00a52400480a5631206180488412c00160e9010920360220000402108bd8048e18027008c00980624530121040c435824a51018609204011800cc02701228a1206244418004142820804220422d11229c282d88a01020c40108a900cd5809005c2030040a1011b3c3b902a6b59502770f36),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x200008881aa11000a80c080008180000022301038007111040082ac10410902002a00200280108052a000000a80818180608c00040710626802138000248002100113360040060042808020201826011884449820011000006230002441b100a0020400a082220040a2282500800f021a3400020086a0054040008c04039400010020109882838e10000801004a000048412412468200981402104004cb100090a02108090820f003008800480b2206264890010090000042480800a2808501234040c8080000500248c284a384000108042202132012098101001b2021a80340801034008a10020015600b2251014c8800008a0250031019080c80202a4400000090140204008170e42180c0010800c0052890a720100190015837004000000830082c10400128000c0264824000a0418c0043048518010008380c2003803085002010428800314060802012403b800102c0043080c622140352042001020a121a082024900011c10120842200c024840124108200810022022000240984108212880040012422080204240804842804021c30281220082202a4480009006104020160080486090082820040920024a101800190610608040840ac580410044800205141800388511020234003100c0405034080421c8b024208818000886c65200011410410a204080040052a2b1014a09031002924400201426208110040342200d40800060140060008000020009ac02a4c02012a1421000009405029088460500896202080621a8200148000004492002083821001e400080050400000447003c5402020151e007110000010500080013c00420e082002491000000940020ac230082023488050310884a050148000042142a4020192a01ac80020000080030014030000815802216010044082321402001124a0046048294046a2a500100081022841041440002531b088000c0882120689c210081605010180460016202044508e000c1450200091004100d1a81081008304304c000c042920024810020a0804830900803402010430048000912a0220802240a061c20100a10900812102008221240010008a4208410c8120002202200408020841240109201802210824041c400049202082c242820400210256014223180861001a04000ee012402008301460008a1040200508600e002180e0800400c5090610018c102800120932018000a4001041a08060800000100760d4004c0040272848a50018008400180c21387408010201404800000112a020098084c046005202880000899404522680354002004288016040081600ac2026c004040c824026420221008400010e290a189200500000809810162405080a28008092100000480400489323022680900088060078208480842028480046990010420140c8020b124124109000029004008000438e0a08c840200400014e010188001015002b0802000162c20780080520a228100222082801020028046c11200062300000440020c91108c40320c02020080a100300100366440042000920000e4200b2304701000188300c0c080a8000002a5008400a002002a00204841041aa080104447000e040622000000c080008180a800442ac0888000200000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x420916016460000804643864458100e10a803021b6e10c105173e042a01c06824a00180241102808a20060000e2a900c2244152820500241ed08002006202081800200128924448108a710b2844c0586030700700002dc826299c0204856208190f10110200066100a4104428030683142059020408d4d490a1964210114d0156054002130a3204416c0415090e2c45005445e982000518a128200080090058c0b200a6e400c04001238008a90024180515a380140561112e12c420000e0804080023514021892143000081a0805010041cc2469608d603480080408534580a12651614240090402200b05816d0000015318194140403604820804041142091805416d0800a80040112009c5890980a000130005462042004204011064302a41188014218016010203442b2090a08004c04100104e07212a029101124887810040e61505542901524001d022904c054840ea2419000405590c84020ae1336006c28012074972006046914161300202482080aa2406421508098000008c00310d9102b091218401122630c420140c00e5106d48183144006e5a0020620082002cc1f2544482c004e080000a1a188018821023ac8c8129548482200d0023020090922844206c0dc2208402120000715280604004a80040340e8600912d968c2422c9604872042001408f1129212708300142c410f8080914a8d9180c541521490a410360200a1450580327ae81083080002c6803480134020029c4a46000008041601d6848103022536050c005b60c000600210011181546050890b06904cd0801591600941c808880014e221803420a0000aac10183c84148010d19503064301441c0003012207104810250644130021c1d490093211414426480495c1c2006411305204090470224060001c114061306054c5840094109e0c041aa80002821600c2239400088809c1480344d400859904b0684885031540c4400420030001836d001850365220604090b5c0341008000031291ca0020164009600b1a0000860840baf2600d051428020360412849425415180c4d8a9448080f8411a140060872424a44788140021027090349a21218b4da448030b81601000a90010300a54700002420108221d81b02110a24848020620058022090954a40989ae204208c008c2c280000839001a0911527c19a0020802302002d3b0011460c095b045380181402118632244010c24486a044d8460018800000c808542130122a808209202006434144b103002749702400a1b0036643a82010984d5010004c122b8109501904a205c00125404a15505433810040f089244044a02a4270390400410190008284826a116020403400c214008c412a06130440102100210231500064000280c848d1c8024401000a80085b41500c4821441010082090360101414c0c654000005b40d0680220104801214345324280d16508100800960358834b1219c1004050082c08000614248c20145620008100838000211a43a4443501400e2d4500c12004a8800e24001018013b28026818d00480080020a428c500020cbd11500511a384854101b411026286420015035405944042134c28495958810204d021460b0600a11041280433000204404784c08235090201cca3209da0000700706030d01910a684728840911248a4002000c08202300200085bc12005020a5411221804aa3800030022880a0441200c002920b01c02a103e745041843b6c20600a8438040d1130e131008000313403448210000000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0xd06441820970983c1190400060f102bc1090a1c00c0041150a401224012006ac403164004010785501280445580180c9806609482301004845ad800590200210480106849a080104080014c45ab28326861040000a25956801124011b1002924e0001a1a1131c85000c1e38c52202160e8840240e0040508a1800210401211c45858440d80401104841600420990c0080120144010c96c0848a2220028892472151430f80b0208050462070cb4c89e21001080821440321600340162683dc0500810000101e701a20084c384b87414980af8c321600003143018121102008a502b74254850130c051080731820688619011a0059005600801800118240c4a94808a20120850800501080c0b0b02cc0196018108a514008120021a18719c8412863230a860017000000d02820ca2801240821321202544c0c2a001080849cd4410cc0848802846ae041269017042113008090505182809c40005a201031aa12148400158070453052522c294012ea403801a200ca40019a120a2506a9bc000885102048000a8442828048154c08410303000020082902a15c37a00bcda1c8c48482400a1891824500520110414002c4dd42d005a401902160030804c80c61502081111e8903088c2008c04493802c45150008b4008a026180d1805000710b00e0801585a3400408b4c002013211002100400155563023a0131c0028482221c8200021222ab02011248650804822c058a804802104284033806280023928b00280400a1304222c3050013088014134008340010240e611af028a0000c85000103880a022c29523615a4010018ec01405041038003124c4162800106084050082590024420482d244864002a2881e000ca4e24105411022a011301870a8788c4c0080292841640809080c1004416051201a1840924a608004ca901c465480814041e044000442102285a084e50020e80841001108b3034004d9590003486014122480037814008da1444e810c0992c01882082028000810128ca3085226081506a45004e31200012c764c100005104056680268460618878c00a3e944010420640c918016444085246920302340d40825140d1048200088cc6810300c40844292a0655390100358909102070002270088a8028ea2004026e9290880098a00341004cd00680c056601f060d0b042184884100882038198202201800280087a091ca8890328900118a2080450b0c44120a240480018102829c015402c0b1488800700600090d0c09050040000145014501081fe417c4049082582e040522c0808c0c1803105640044008052024c171b00a00068c5b00008c044000860448160048044052a6004823da302cd00005c00602289394004222200040431a01024298d04400c0001058c89898a02840302a201240148160dd018864201c6460201ad21520000044210c20600016161129a0348e808a2432084644508240203290418e03631c4180128811040bd441c45030282b0400a062100100642b082318a45081827201140010000c1404d020206680290088044018780000000008f04c2006c6c41e988404000811209053a0a00c0a640840800740948a1820a308204550004c046a02000225042132d0402128291090121863c4281a00441b12e2d1401994418800908206800e02011a4101487a6b10b0225400000850b043058100980000b090660e000003280aa990820422c934908200e18100402011982049618f2040511126812460c40c009dc0080805246325003214c0058fa0011288004005029092d000160150264c23548414202f006800011a0cc050020c11c1800ca004980c20050a30080000000000000000000000000),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x101a2804911290222588480b647824c020900a0a428a2000048220c81880815388808286416054230020924800c013c324a7492840a15220a0902000a5000b410604a0b20010c04034403008c102307041082040202005c8c020464148a1150800c1403043580842000b0832a54b0051330021051020610345800988a30036002c402462516a201390a880187435500022408b082132418080e079a8054a040a2430a0024001ed4094640e11011c1300109c0c0481c1138003dc5080874510084081162288102830006c4600204702488520504106d61201041310022a4800e402808d2029900cc20022003404a5240010c81008741080a9642214033413404834941023080100204347040420050102120389205501a008a0018053220226b120a0032008804081020ae0210c0029a2e530c218a10110478002200048a2f40080ac8c86940588040c170400041c44138a5200a4b010010031420200c09c0ca0e84105220d40080247344422582045002821024002129c86414a53c58524000003100845484120201483620321060473a0a08e120938000400148b020118240a90441494d0000302688006010800800090302fa31004aa8aa2c8a102084d406184a0012d5a801801786f00a580122183e80020810003104181a700903c9409873020008518440001def805f10808245010c08050481204680003246920500099b6328c20400108c604ba0038192208c24420250039a28ac809c8818c8882000420280cabc25a1009020102491db0211e4088011e110411809a18012c4400104d0c0b004e0424140513881202b800a02005490428c1827404004040400d0205b801302d408200485148ac3b02004a006108380419102007ce400540685001120b8c171205901561384411001050061d432a0238002013a0410a81101200893018004007184060181099400e3280017004250104c8ac08a2ab0218045480441622950c083604c01008a215607010000244a604014c104c02206910442541003008008cd403322ca2240064f0080202a40710001106502e3406944640c02a8a04c8a03001084cc00400408000077a980981820100440c842004054a0251905260185000140902c028764e8848a188040014074830240889020882c70a142cc450c0c0004869411008850820240048314110a41488f302202c274880c10048a1002332000860908000400762610484188d08810c0403406a0328130419400430001040c01c834280000012004e702c0c200629281152240809020e348c4d288201e000002212200013b26040000248361c8201072c40004b8028a0030964150010000c006862c080018941021a810000c308841454102a8000240612248e0802628b503002402200583214d08360c9948542248230680040210e200428108c0021019099580e2020014402350de1020a84100a0008043202b6a8150401a8202143a010b0800220b40122280118f00109b4750020201ac0020a4621c0124801c0382068e8114048500100405c8006000d8232414188e0ae0140906207084000800e14160608988580020c0c440105632228426d0c234480840c80b41748404118db6022094a460c050602880510162806084011004a400a109809182941610b10080164331064494041c6031204483501e40248e8040881688011001c02008401b329023a0828a90220405a2440c30048f8808260024a02100840068182b08820003308d8000d0411201852103b402818003403808000694401428323a8a810000400520058400882004a0124026c80404133088023020a094163026230000a14018002148820863a4986086802a905818110450081bc054c2231052c0c0763110a24020e05880494060a2060a0b5410d8a0a03040406cc08448201040040081c90c8074228142020100b1904810b089011064b298104920084e24d08090069002d8cc1212602000080100a1000000000000000000000000000),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x9c04000830c00048c002a8856304e044081012c4ab4541401640800d000122016e082084080018500000000020206834452881120e00000ae0806029042880108450154810f1000463584800c457051248e0e0808000102c0008a001300705d0025609010501d652201294010a10100002ad1490000404811151464810a1e0008325d228560020c53808223c8a0900d0c8404961011140208108000944040320809a035000424310aa207cb23841a108046a90888868158338249404820800090004010c023083cc010604350120000112180210201810232f981009010e4018860062cca0640419c03901171a66491854040200208f0a6840858a2105b111840308120008300003018a030040484e40a00a680022480146a40002001002000001082900588208860c6480042961c1888f9a430054c8200a95060612630000860288475ca098058148404c020505000000180944080001188580c042200011460800101071848310288140600400640149104440020066400100c103aa046000020061401044a8010019474b10608481447200130102aa44042c0041091000032080110314d4b08804045f14b03102129041012fc0c41519200502a0412848e000a18002b1840004241000900a4841008000584361000c0b52000042101401025060000c0a080a848308804688959041b4004410e428e018068048008202814015241080883602b065c1051001486009e4c0a524080f1603acd815105001200164022080188a4601b241335780e004201d0c4c30a283500a1223240502520c8000242018c0801020410a5408040e89f45a02291843008022490290048020501013200054800a2900a20010080c20440308e000a11001c91dc4602502c481a8002b04301480340c000030026024cc5003a040002440804001220101441302c720490074200161ecc22497b12a0901902c206011b01001222900c6041d9330a1011a090c0250090bc5611c4018206c060d20068421973036501900992a140220142a4c804c05360674c210b00258301b020c011c4351e848052018482c40428664dc1031804a22400406c403021a04c0482a46f492219bc340021700490271a064114000224001008112000102e005199203200600001816009406106a001ac091a0520311dc49c004428003086011021808040022804a280095000264040502009004a0492200a0610c4a202d17c8b81008152840020400818c02120000982520501a6224280560a28619185c02100380f5664126c031288c008220134002400504540d9ae034780812528193c8030940045041d306a03608008412540140a020800900b00c078a1384110016c104d488b100884090a8082818000305204014042100002568180043610d00008041092804800412100010c6a000c28043890a4102a050024c541181fa404104a4204606947d101008869584604400826000044841001a1011aaa040640027114090830469714800400a9104014300200003102ae04180400133002001110449401300100301408a046090c70404000831440002210180d08c40000811480c00000050502019010940d00e829d7108a03080006324303054a802099500612cf888c1c34a100013183088208d004a08400000200400200012b1400922000b280281390901006028c0600006080024096010c446d04228d0810b287882002010150c49332c74404e01cc10130299a300308c01384048040cf862040c0204200c24400002405610304019e0862018401000480008a09014920e60d40b088884ab100842c10e269f022a8461210005600c8082601011480008408201444143490109858048289e22080e518200350a25d2608003c284093145044090100004945aa0000404284214a4022535c0504048352005d06006400288001a04000080838389a450751180090d63100047840950051084008a104a030083a800003824408a51160b020200000000050c00081082083b40224000580089340141516a91a4040811039063108aa001890001860800101c8003752639f4e85b003685cbe7192ba),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x27022109c74800004b8e4211039101054823a12a48125485c412a080c200000439914804a267080000108082488c6418a909518263112410240814050a02310231014280a040840922020a0a802401505040449024408d01802017ad7a0100602c408c209881a4121a16858482581190430020120f29aa80055653c12010030602908044880660112201094060424a05c0180a6211940600e81490cc0010c981088108110819308003069888c0380106498200700c44659c8ea21014c0005a0003280845713a18a0a005990252902668014146162108b058300259a400c1a0d1084610882a06d0800000042d815044204008898a08c3a815c31051911002a040041c6228800045118e0800810a05008192421000842498100a05024a0458008840840844006881490481a499000e54002a70009925812d0000202609322113241901000028340080806014b0d28060101002c10211209081827cf906042412210325b05210101e80017808084a0da480598484500082104002884866803610151103826000641c088a8086e019210201e02048101e010212600320d0130a1b200004d850c80b04c92508328241c05280e09053042925a30840103940a65029c080210c5a04603480400e0301c00804b01880004010180339a0059cc0180802001a080d21841000000208612c04160488a81290905891a09094815112352004410a400848400942088012a1000c088084a07e05210110300083224800012460120189200004913011200c420830a050c1042300488042590818c8106498204c60426909090431080c04500a2030108c20900288009001a258069160024004500412225b84105060a0821da4448220045254142000780010a0a9288004c082820801a08105801041410324002568000b208041340005a9000829c620001a0010800580004639412cc0a1185600102001a862140cd36aa1804a4108124810825201855693082350810e08c41c2042b104324104dbe0046100600862007db20820a0841e700460b4188039e0841410800c50500630240c600a0a3001010006820d52000c0012ac10580021450a4800ec406060237001250a2aa28524007620303011b8009285152000d041aa4001800255820b000404006282803181206300505180080141083ce008c168310073c1082820826df0023080300431003ed9041261046a1021c1188384085620864b550c0252084092408412900c2ab659814230ac0020400350c42819a614e310000d00084002c000231ca08004ad0001641008268000b5200126041410400d04082c00820a08190008a4a8284000f00021415251000209112dc208283050410ed222411051001200344b00d22c0048008a00482188406022805101808461048084b210319020c9304098c084d212089006210418502860821180244064490000248c024031240000922608006044042503f02908088180042a400882148010908012841100254244540948482c48d0484a40a889134101a43082000000410c258082c0020080c019cd002ce600c040100008c06900801c0603801009603100d18420081ca0532814e04010862d24a1065048380a501c120a6085249906809850d9000026c2864058264032420403c04090203c020424c01b080a8881c13000320e04454043700b30908a001042080051090cd0012d82908080f4000bc04042506d26042241210304f9f20c08482442061a004040300a5869403008080160a0000404c1264422648320200005240d24c80072a001538004c92c09449408b001108108108800d1029205028040c921080042124c080502840800838c45100008a231c100102200444c50461d40ae18828c8880142110540da1000000085b02a088411084582c18012cd20060d068842343141400b3204a5204cd002828c2e4751080a60002d0001940422b89cd31118070020c930400e01888cb26000864c084408408840c984001884940b803014c423280c01d02921830148402244033008910084a03020040241e5355000aaca782402006104c40d2090d0b42c2412c08c8218811a0300402f5af40200c058811a0491010505401200a82820224810810280a1404620462028501408100412446320c5484a8c1318892081840000087322900944ce100000210082a411d09524092a42e209504044e0442138e900000971c8422072258a17651dede0cc1edee29ba1468),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x950044121380172093e1800281d812a006193aa00b01001062105e8a001972024a14a328c10104000208010b0090264800a1601c10dee6422004500a18a82144952080e64080200080c408487020000041046013044058462d0012081021a2032044a0480518087508a08190100001842020044091c80017201a07374561550e40e13014108806923102070087881101061112c0840205c341a80420004000838040085200c436220c0299352b460080a122980101482012500901200b341042b30d009b02220a1817814882901240a8d842032106400b0c00091014000069a08f0a6a80150090120340111a01a01409a860004a2001a928ac909da40886082398104071229036a40a88a1980011b20d61280d403050a8110210ae06000504c000410940a83264241400cab5b8109a8038814a321010c52004010080414740423040100aca239004124aa8910828a42074028100220e0938c8222d81a28482a3230035044c604102901000000020040824c810424c1408201002392c905c03424021422844c286414ce300882012210a4458fa0518820614720840480010904402680a0212006044003c334241022c4685140102480850489001410000400c0420028080806086196110b720034c144824057884414c4c0a20111a245180244280018101a3721038cc8680600a33082616668348020a8b24c04202011840052600000408a20a503438032809402ca260d416221203200b5a1040440e0ba208469816850930526821000480981672400d1940304c0227b100a050008c0b82c28440c418001c81e7a20812002930a1852080088100128633288e6e000481247000001b6040a8908250024840180694cc200054840019044250409002a00078820044a136a246a4109b04c031217b080100c05821822232020c4d062184050825054084c2006220030108602046a443086a03d3002064229a000a608b0010f600003014188060a104c21002c4a104804c407248500800511001010706882ba087000214044912111e25002280488003002400490504203a0922c31842054040318123020a80695134d0039083952200f180498282e039004246012000143104266086060410140b8300024a02106040b00cc1a9211605d440831106000a8620c400004009b40002a2b03008201004b001818000416e802c688060a15a0c0e22488980844000c00220080182100240cd018346091011088018004206380d300212008024111021061809020001a00205a00b08e008084628ac20702060009800a0005148229014ac0280808059878093810620610009195e24202a2500047f520842840c020a03a202590b303ca82049012a46828200b60010a2818a2000280000a280304203022607620004605272062861c29141c164007104c35a0000480c214218424480004410821234210220891069c02a00002823004503080890b22000042820d03c0051000c31002865044269ca2519009140c0c026008421548691c40420302980815c6807482c54c860a601214c140011c60111b2cde00204400c3240c201c1106150449680116170eb28080512341188005000200083951002f38ca024601289821d0405000ed6004fa0ee212102050920146275410090060000080441caa2411000084410582640b42938620602a0a6a400020058c4410019441128200102281960008106221249035020880000209651c021060203541aa61b40a00444711288208014000b4c11858520c800800319040cf486860905900208402918c532040828e6602080a3748408420a290186c0100211000d03a24048084b001620103022701a403174702c2000300285828914a1200900224150409048c0ce0a02004422c0340100a1302400413801190204a10469f240400840d01c8040c018a5158c0840012144e18120720e2144400275b05001015244000e40401948a088918440040e520000b00771480082802058001130c8d4aa20020508070882040a0200004589044210010488090d01000950490511028300096038630201000360118801d001c486084c74480c0bf020880040362d0180361044545040000000120408e24c0089048420002a700208612280290048a350019218002c40110008031834142102620111a209880878968810407a36b040094242010052e00a092206527210260076b1106a480005d03480a1041d50020400802f40023e4108000a60250040a0008019005890032a41694004016104440f4c300106904807909600ab500b2648204818a1408b8884d002052d080400874088c050114140c42202418110108140020a2cc40140402721222800281b400820a020b028a722023182210dc8000400c008b2a201047280a2160014a12a3d04084a40c401238000c0c00800000640919440050285404061240406140582140000000040b8c4192bb200010820b4024818000849020705100a14005197008440070c944559206204320040b3004021c05c080d10700800e01a40020c000c9006086243c04a8e904920d180700242a0000214420080e0231662802450c093131b545250a960000100c01404e1d808c201602208041c822284402200024000003a09f4009c18000212945004042004a0091414035c0a0c9af420902140a049460ee0922100908226209243432244c0439000200321557b306004218a4001cb02880460002001078190011b083084f250225524440268a1041008126402c68101006200ca06400a0004c505406600142c40c0200028442020a000ace172a099c419697f17016967dc66fab16),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x18000400a8865030e02088419002a4a228221099582c468590258141404c5005005220c8040480016608201428a3023020e19000840028a4280e012060882044b8f01083c490248250c0823021268200a00a2043c108031990a11605061b10408a6003b02128001c2a300100164040413100960204b2c8560a0108c0d0031a49c1091004308808a826664202102444002040ab20020787c200241204b040920900f3814902711251028046000882823821208d8801052a1084102000334050082c8409a6240014e489424b08000100cc3910012e02300a148108231900f430a1109210884250407032a8012b2401402870048080c6204401308180428482082076a08126220496044820000c2024240084382a5ea0e2688d82c4050d2508018a4282032809025229880bf4401080016502008822055a198400812c00944000b13d0801409c2164040d31d00481800140ae004000008a567205b180ccc68184800421820cc840941200038422e062040295b401244224042f0850448a0108c07991286403a0c41448004400801610009a202600694858090686480513c4202164810202400410d00f6f0c407402d020206200014200a8a28642a0605310198a0022d0c681409810204202202d90c78015800701c20c00000141c99c06020088c040492b254fec0028410180c2029023401c840410aa12768b2045810048280ab6404083801031065813449400c024a806f0014030081c119148418820404241ad2524104800544501120c4a010020bd48239000100086e00001900781c200850020d108821c8058a0682072803011082a0b6f00000440082012b4d811443288003005cf0880014914180604902480e0106c80501440248040602a9304012a16840440003262802b351048079311240a4a608000801245e201900a498118810a08dc00980e0a001564aa0085810306018c60130401001230b2244112cca803808000040294a111042508230eb00565000104041448140e9000089828298216102025b0425008820b182911c013c40240002c012d1b1000a006c007400a70480001d9c80c61400a010140f0123020072000348e48048d53010c1a02004a08208840070e40468439012230c1000205b51e0028143134cc0020c60706960aa0000921020322c80a0000c00801838c7136e10014443040a2418c8201013002930888c145a0102006220a437020882409c050406301474301b8000820c0421d6151a0001e0022024851e00006c010bc0429814a104020078ac88381202202000a3d679cc204448048102802180c24401188522204c005c0f440024152840048c2b011c00ca000990a60006041000028059580aa44d3281030105040802a100aa000125e0400411154e8a4305488b04103004152040010005c80c4700002410098212c118613445221242320810403002c022081e4516c04940200a500201480091a00201d67020a46412e000809d12b91812100002e0654240d4a20402800542248212283051e64e0024680430161120222a9242180502224d4280224a41003000b20615082891ca6a09244888c1354080082040ab0a41510112e844c85043c441a4102012009c0404028aea827204c30249d0950a00e1c1100a502020025502a1f082a00731000005501403851c42a9523c18095000220152096040c04005001c091448420008442505a0810361108ac107041100a160282203015133503280ca0008c8520a408848819cc000195220134020541091c092440d241e0b2408091042812a8e3ad10062806012154103180000160866e48403804020320121140c08a0c20a40cf04208001a25182208e00001a0800175881841a43077500840668040503010505d2023406038008ec04121a0198484045529803120035303200a2a0021011846a88120042580856424830054228a030938b28101581801c92e0028348042000082412258006509696940805a14d1202049839411006d92020c0093047104510083b0a22088580041000011701411e888006810288c114804620a207e49241f00344020a201813a480023441008422a8300442cc240911002094024326290d1380d1a0a008a62300081811d5c4000c05264800102480a004468660888c1c001c131c08220c0130c1148938001814c8071c84a05078000cf02410218a8945c8408000f4ca184a80489ea2088800e8061090005300b1082380084785020388e88011151700c204180c4a182005800c8b6b000810908450000200200d40ea0e04087211240e40081a43c44180008644416a01d80012200c4042a1400912182e382806142884007608030581c0600c2180243108c428036220280050948a32a13b1226308007200808000e896410403124ac12d691002000081830c2004a818614c00dd801241148a3480a08a0c00300928c01804463100328180206041932502088020b4350500062400080f290800c600901b849018950c0814220443c8033141490911800bc00840e30826100b86a800060955825d00240288c4842101005340812084884d3001b8400086898d052504804440602060c01601800312000010089c20102851ae024999224042120806402f1920cb469441022c002440181f0b9005422211200bb912220008a20814064683502000204430a600145613b040022048886009b86482010b00b5801004e0985850340202ca10a1562100a6204152480446544c04c228108090aa15808940118c00418408b0c301d402c0900a211a2634109006546101002101998a1842a84e8924604480080900e000821050a214240c8c1290430e2044504e15010c04ad059002808043808908806340048419106c1240c20826621316104248480398001053204503216c2051325062100e24800b4032020c52106082025498d05501320dc09488318d8040464a002108080080500010004846191428186a331858a8744022a273a784a132c03fcb37ade1a31baba),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x60029340299c901d1085d212c8880005a880852008a99241c628213070541040089900598310803c14640100080300c022811b1230021086c10a80189910d04904007423c0110010300820801843a01860a40c90885040800450700142c01028015602640580800822120148044a49d2f424989401888451e061a1c08029804830851c00401b9803620c040c05801000c144a441c434a4b02901f40802e24000a04a016208102920902020090c4110268040c262c461c00132518978044084023000008c8e40074a08004ca1000300125b14408040325a000c28082028c830a8823a89030861a020cc1000a424310968000c80010a41066881a142232ac060ac2442d5200d80f90054081000a3b0f000060a5036640a04800441bc830b041500301945890836080c00bc0806d8220862800234d24240001015b82930831614d0051c1080620055ce021020019503248200209102040d80212362021402003a2408340a004401030a0238481e04a840400187920884a03488198230001c101122809052548000628841702a0c04001a8c2201214000082822109574818081022438c0070344200888520179028209e20000412c536044240210022428660080302f52c0e12241020080400180043201421138380181511032480348128580700820851008880006308808408091c8bd0a653000a2009c120202826239040a40272800280e918a881080402111900510b00a20890424019444412202b6d02a955040000e809202995924920042904000101460440200b3ac6003c527840811888410028004a4c624010899b142080808440218100b801024045a38e0120345201a0234000013568825022220308c0008db0060e41803095741146106818e008828804008c4f9508130414800d208490173353428054a00150200b2858102820c645615000300608180020058442128020801308802185a5880060351010216f20209006103cd012201004c0801008001e15046009e00149301200821a010180009401100a10bf086102075082611128c20280c204842c11682504220914015888000000070d009834888200054004a026061091011040045303029cc0100c90824034200c045c2019900140004200220531214812188100700e0375c481806c20030188a8112414fc41288580210006021210c8350148aa090411028000d50422807012011120d500a028b100908125d01020080000602491624401161540810052000b0c0040804174718070d008012000160011d444114a01500490204080048489e10028040042028c6388429c18002c609204043d82150822058a0444a8080399005130105016804204680100a504280302100300c4060003090b82022a88501361b3414171008984100422499c00022510724434a0202b1810800325c00430a83208840c40a4840200dc87aa0c5a0300501980002019080b590405891903280403202045940ca8888214a4014280486a40680110c1232ca2c81062220d8cc840c040041012a0431239c8a0c10000540548e53010229051220904900011050c450c90e1049080006400840042b301458506842100081842501200091e171340d00800156244105582608208320d5041123540008058164743c48003405210c08004210b050d14066a100108013000084904384985118504400049048224104a20406538950150000418289ce246102a404100101810998d822230409a29a624184400b012b0900a140129420888a9814d1820260100a604c48d0104d68084c0200008c0500602d182af09d8020109281181088260a861001d26000840c6a0202961127045220001cc922100410c88047414166c3640d08aa2020e8486000301180600420600a105280400b102100b405040645004ce00808911028d022085420de101024831a000c1da108e318a02100100a0043c890900081020490054029441115c4003400024008058700c71741008100186800250040815434401123449203000008020405d2408480468a028055824440240700a210558000a04410402a8940560984242030004200d08a411f9412440a88c060021b00c091d760380700428c240942465022002100014004cc021d101802160120849804019ca06065100104404484303202900150002088960c805870000000088d4014482210520b441a1090218080218a44432085702043087e84280440149000c0402c20802406494003c80310543c000804008190040224059e04300482027b42040456030008d2d0c2008864008200a42110d002000c0830060005435131820a040c0a68020540029500a165667404908258009410640854f918801008a088038c0b04314417548600c1383006d880018860222205208b564000016202c02516024038e2d10130400e8040c20110808082146cc88401231129000a0041088c40810f251e0031ae6806011031404000104a10024924d4ca024809800010554aa05b6a022411114c0121048922806845004c44201008408a8c4b80a0002720128104e2320a020241c80228006532c5e89c4808108088630000888045082080500d0a409600926044540c00e0e442140271000c00100802041224381a57a060080330a12200420121103651a41000023c820a00f4025088802116070018e12204080c0977484220a08000142402218ac0010182a074108a3000095250480a244041c000620cc009602908824f0c001010a903c090e202864401100281608122e0020142023624200d8102044820020926054c002042039d5002200841c5005943460864a0ed40400012125962000a308220db0081e801808360848d14c0600541068609ec1100090281336052830000786e280040815004f80d80255a1121a8301aa622142c08b304128400098000b484612128004198202c3086048ae208a860d8a02080a18002d26010081146d24006000429900082970013898800006201081100e48c5264001c311a3218100b204411848028204824a040823402902800123a00817c00a06929611c1129141800400d018101823600cec01001c50860900ca0081c2c303c51088c0148c9217a5c9291009402422080088d0132035400a0401a14007051000810508849812830c02e10c0082080604004401e01700104905844c8c00a841b0842006246d40a201806008004013141e008460cd004c080104150706420a31c124ca880250808ad0000889a425d0845c049cca0164a00300258b036d543de7d88cc46f9ef0aadb03468),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x412810000bc1009701204a4181a040e1451828a21018e090454640083180051306040f0000120a301111880701a2d86280220911221e08c8902105804262140820a4c8a02000034444018944872ad20050049a104410100005210428821000150e46c0e18e881a1020e08dd12283000d4400580220031015a0081528a801210a618100678004d0a080009a204022500403a00a400580413534033a2890118106f41202d35a08120040608008122e043090c601412800009201b1248d4200a4131ec40000008640c200c0568d60082541249cd0402444001400c1144008581f02509186122209028080a985a009009b2108409094254601603092a10000098cd000591020d2c304610a6013950602818841120140810106c12a08004022c80843a15432180044445507360c22001640202470ac881008080099242958250240c3024c04028320a1008a03668e004820819030843c0010a8900c0868044287906004c40180084520c507420044c496421903400c207404480047c482025020800235446850334a0000018005a8448aa6142e0c022a46400e1014c166021000645000010188600488606906580d1608216041440601003021c250d480001a154191860809292602c1a00a00804985308410502319404301080a21112c8441002130335a90c090018000a2407002b900c089904201080058f458c200a84018900400055d874003033109814109484603401028250429f700100100e801800a0214d0164d4900890101880600668713e188010405c80002a440d62222840080cf0418140531003800e210088302028270a102092110485341414418812884010850562003a0200414488a28032603001e1a448611832014f008404798000908016448124a00040000282802182cae0008150ad389312426060c601100016a00940d204030111181f290004280180411400a0890802c93819b1e041482501400498440c31144000494ca15864c00804008c1842a2032e046414041017300030f81d11002000b0308822902c0d82131020042b4a0611082090c50440316007100800200208a1070230806200b2a493462c824963396000a4046080c04150c0010204d22d210081064000002d127614251069040806210011000571901128c34a4604008e407c2c80b522920c60c88688000480a00048031544218c030142889880101208700012458242b01005a206c114642102202c0218148e6108104b3362510140200b0a000420124000800e28003890135880d5481c0280029c421041f0980430a312380005b01300442206e60102502140620021a02040a883c1058023506485920001209402500090a08618c52b2300d8692208211000112422431281280080a1810003462bc005e838080065030140aa039a1a010a82582880440902080810cc100101008a12218709468194c02448412312aa044f120202001290002501c22d00270c605606900104430b8c90200aa001c910410c61c602d20c0a826c8846220008000100a88038950400130a448984291848030048904050dd218201086020b7411008061c0050101c500060b81017820180414200204d0a9944a44860618b10ab0000068004f48280040500026118154404018250d2d84280164007b22112211c1300412018188610480e00300011f008a2c2042051051206382c340240088802f480089014910281180850030095e803850140006551081da51c40041104a0122800080041710881809080a2685025749896a830c8001cc4aa001b0101040408001e29b049b1e10510a011491a0402044208085018056030810a401010892505b8200450852b0408ec0012000116000503a2eb18c0300328a01000440223055a94e41081220090c112000a09020292c05280010066e00a2e2360e11205d450003b90080020408b243484000a2162a81a744400081700018424420a0809c4200083842200909c4508a2240c0f81008a10010308416c12189a2686c002c21080000326030840b85048051112054a80635002d06100224a0284c0022452016408078630588102830014280908a0ac4404d0308801708249114811a40b520e003622009a00050108700141340188003082035009cc6c4011603067002500e241800805a24278001a20a30101c150109801c210102900520a0b18588010076020a1050106448400a1e2056c2300a020080a000210a855a92921a08320415600a4c99c1c203108cf2101111e040000005133201802414004026500610443044731180195022481408009342ab07004010d30618148401cd11802605700468a80100c1010402870200101c122a00720385582642109040710ad014428640841188801ac4009000b8048b408107800420c08c9020005406f8520442840c702a0000dd240104ac7900a040184009c09400304881186805990442104385b010000303c50149f0c008911400ac0240a0c00010d100800060409482d9c17a0319102099a2000826d0c0020c8485960820074202061642400010a0082c02666108bc5201d710820042601c801141a0032101c44206c050211185432000586421025090a1409c4000140f085720006209253000049129048e228108446124a34000512282d0b1904011040208119c07a2004c4311a0043830b011008524c4020480244829a4804060c10058a7128020c01a2c814c0200a14580450484724020803308002ab010b24080100316352412820092005560214803a40604404031090bd8340232580480000a22808a32145781410942004004480c09a9268102722028803532020880044902338082583429a40148308052000083a2e11401049c48ca89002480802a4d196114c00041801b545201000d21008112259c040f6486600025458700221000002090cc08a86d400238222930424000b2004032988940b06020040c180040108105631261a0850050448108c12282044404eb1b000514288094000140709445440e7e0211080090111ca22001602c4041091d1404a2540042449100c011092200840254f100398c1042802008a100c08e84e01a8102cb120a802222089180402240848901802e80a3820c50b2644170061211240da082101032114008229044057222080a4a810001021a00b0023678100805188182c209840c14840275084a481042d043171184a89108450406400040126024258109090001c84e00e38808a0002b5684120084c98838100100088101d813a451d013101a012c2076050001a0684484400710c5d318c000960200110248aa70100246002353240a8102154ca000a0030886410830008801240801340b6422560500ae909100180000000000000000000000000000000000),
      (149,59,3,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x10160aa01800ee019092010308288504c0a42b0120b00500a448042d0c35000037680008801040c92260044a0000450021c2d48040658900050202000c9e48aa01504061e80281012c61a21432d040845024204181e8c0748c02260882145a48010010086235340009400d20342383f0858010c102188939a0252c6000002802c8caae033828059050900840442000a0000c0d9093043b8300680810072400142626a24209009b03803000000902130448008b9a1a1098611045021459833041810041c00194020830022110051000860080094e20531620412152145081008102009140205962642430008041820512a0018342015811a20199880e80010200002000d5c040842044201144b8d80e88151402000028204008049e8800805b00283b590b20000220a1c5a3249804018c12e0a05b08040a3088083604457a60048e408210000b040081a0c250801038008643205011a32880035200a130c0884e1600c0800495b101640b70c404281134108120419a1941040969022c92008c20c00206001091c00a01807009a80c8800406e2c8c8093c0240144903000000001288922c17089980067708100800480042642480520d832280008a6a3b21881ae2001300542a10a1e2a2408c056610a82400111662d5d460021840ac00801001c807804a0292210244c0045014012334180018864002c0c0830348d41180039228428886688282420202a22e498142080c11c0849003920524a0094a81104c8605034822a50d042809211842940010780900489801818a900220e9103010a607a611cd00010a2c5004c628220424109200284264001040c121202c8a530c7401089110306096007862040c30c41100204004205a88018805710232004240b0c84000a18009514081a0bf0604b400428105460c740110045a893292384414032020a58105946814c981340006013404883069301002a0c04001120501c2012040a260c2cb0221d8404fd249c4000000855412342001600a4608221000b651182198300009301820a10004800f7001000328380004410808524c32450028026022d084b4186020b070a5028620020234800723c08a8044661904011901c00000280e00040008c152014b440064003804401cc8203148e5c1811121290350980011a23701000100a901614856140402389871202002d214500502a98cc040008c3200d42181400068915d603884417020902828018e8001c43000090907881009c18440c8c8011281e4000c2020a0d086111c3081c601110122a511000040c0022441628c42004008500102c9c501ae141004508050a004a25100082ca008289206824881484001902a0401269d08942001a2080820022436a10c20e423180140100a213734150cb4023b8001048102ac32200003c350010615180010928042061501109440c2000400088108c268f420a2204000cc0880a000800c428440842084833a46624122064402a304006128900002048210c232818046280080a003c420412100050e16012808c219085110180418084009078388814388488024101106180202040155008600e41d80044626f09330040100532c281006231800702004001c5c440100e00804c80815a980a54608412a06a0a5401110950301120948869a5544362004a0a202d101001402a209028029c482018500114c00a0338001208c0248194a40241010c7108018800122892062120150959021107220a23414140c9304c81402480483eca2001090e011200838e02bd07709c90ad08100240e00884830000249422a10261005020069481204110e5108210012800378901c000800440210406053002038d88065e40402c40018000021501402265580c810a04401014422429005b6a00b8011a488704853100512080060aa620003822082900c3200922480261804a08220e000232a8300082450046109070892c400e802b6d004a1221140401102a40980d5322014054200000c0011a01013d3008d8e02006503010420110008001c048f6000a40042084538441024094b0020500432042a21092000060908803812004085a849c87705ea038e08024403848400229be09009201409906498141416228227044204d4854024230248a240808c00847184041201294c092018824000e6028019440050c02091ca00a04822a01400404580228290023611552cb08948244060548444015282b02a4108315280cad408099008038040191d1c00100207000c6230040a1a65004010062487b2311000dc1380308055401020200c30460412008908e14088e0f04801080c100c0445084c21880a403438500042410211e00280800a3100c0a6218420902000048a43001062a01130224123312e609082108110a1180080028088198001022282178b21884088001000218114844054302100a484000c5430400561e000022612a040904000ee20169854167642280401400c6213821842b6122002080822c00214885cb242102a04c00109408920b0248a08029a0800452290028500851004143ac051c9a040050801002118a3411220018100004452a240444031c0821c443085828202180013c0a44009898110c1e80408f04848000611c000b8c00a0a04820740108e035d448b000140c21580261880010198caa050051425a00202470c8e201014350943404a804000407622c4000c85604a424440c1d38b4602099c01100e001300116940254188001000380a000001c04c40104c331100a881e270001620200230a052870682030c169085a203200e005126192508084110000e0a600040077800900042820c064800060cc20c45368004220830280340021624155080000011c925f9010dc22869a1832281024021c0502440010182a004060b060890164030001640c9940b14d040d282026014110e24a648ad1004401718315040a1001690307e82c081454800c28001098681210026a0475008c008ad02100102004411861810230b0034830604448840171865289a02424181042013210a0024841210220a3190051a28400058c432f0328406044b822004a8c0c00c8900480f040014a10c42480a105852a209605030990440a94802925024e0049081c418082140c93a22a0202120a08b3088a10a24e000c4158960609181a001308c000c1662401405100191204224202900f009c00400801a810c200315d5a3344400120a843350188122a3c2842a1500640023ac08c26e2b288000a260d82500921321000901080408773000cc88741a2488a40000000060411401201e480989a3b010008980ac80700c02c01c48400302001821880249a204b4810414c0cc102408416440a10118768134046d490008180343908818642802560008a62c405026130880e0400852182c0801068000420813890032f1110360808862810086d0283a418c0100c9262d1c282200002684d6e0a006d008008bc900811020a000020145408b80d8e9144021102108101d580020000204000b808ccc022c40d402160c002a45020c10080061213234d0201448020408040851425424102346502394800803080045004422006082014c001c10040c10660cd14205104430c842c2ce880091064204800000600a06c80482122b2321400127004080b0060ee126484d81800028002110108048504d00a0e602aa989a00a0000031a5202ce488c20418400d087e0e216025801480016562308040040092d14208832201897018bc0c1021205108105a61422c31a4040a00bc30105402a893c98002020510048d3010095a1c200510000291003224981040088000b76000056185a10091280500682402a128190508a0860402484c03b800c02a83406c2fc94428b62e7e98edc65f9d1b4508a4fd0c)]
    apply PowerfulCofactorCharts.singleton_grid (-52319) 100800 1040 24960 256 classes (39,16) 456 632 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113569Form175

namespace FusedCofactor113569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 620961441) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113569^2) : False := by
  apply PowerfulCofactorCharts.exclude 113569 620961441 338 [(-52319,100800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113569Form175.verified
end FusedCofactor113569

namespace FusedCofactor113657Form64
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620640876 (-105465) 42368 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 620640876 1040 24960 (-105465) 42368 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-105465) 42368 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1328181c40031ad0c40014281909008b22421445188523018d0052500002163824308024140016cf04021189213814003203110307b48d1000011052002500a024c03942540060082943001281a293a8008011220a45020800483a140c9048491521028c0808506800fa0a02e0009808510405181800d2401874120110422000619290a000b8400588805411a04882d45440422804004c33000006c0981ac814404610544c41031300c0089840600641014c048402c0088106825c408c7028802010240904321390630380100120a6000403ba200628e80a112004420a4542008206068882091a100b000114600124410405b8c10820142446a4008800101001a04a49070280a88000463a04c000004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-105465) 42368 1040 24960 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113657Form64

namespace FusedCofactor113657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 620640876) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113657^2) : False := by
  apply PowerfulCofactorCharts.exclude 113657 620640876 338 [(-105465,42368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113657Form64.verified
end FusedCofactor113657

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table113409 : choices 14176 32 [113417,113441,113489,113497,113513,113537,113569,113657] #[3,0,5,3,0,7,3,5,53,3,0,0,3,0,61,3,0,5,3,7,0,3,5,29,3,103,7,3,13,11,3,0] := by unfold choices; decide +kernel
theorem exclude113409to113665 {b k x y : ℕ} (lo : 113409≤k) (hi : k<113665) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table113409 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor113417.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113417^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤621516121^3*113417^2).trans z)) limit
  · apply FusedCofactor113441.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113441^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤621428457^3*113441^2).trans z)) limit
  · apply FusedCofactor113489.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113489^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤621253224^3*113489^2).trans z)) limit
  · apply FusedCofactor113497.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113497^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤621224030^3*113497^2).trans z)) limit
  · apply FusedCofactor113513.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113513^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤621165653^3*113513^2).trans z)) limit
  · apply FusedCofactor113537.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113537^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤621078113^3*113537^2).trans z)) limit
  · apply FusedCofactor113569.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113569^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤620961442^3*113569^2).trans z)) limit
  · apply FusedCofactor113657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤620640877^3*113657^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor113713Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620437095 (-113425) 8088 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 620437095 1038 24912 (-113425) 8088 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-113425) 8088 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x4058410a0180091c88601c0440021c20101c20b5040e822086020001210a90450101004a80301a941c408453b201043a9a00e04024000518d4c00802324a909821900901185244008000012c44e08119a01ec491000a20d3ae29211044023280320b20540d270034056081009410cc1a02899296de2b848),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-113425) 8088 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113713Form12

namespace FusedCofactor113713Form148
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620437095 (-69905) 89688 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 620437095 1038 24912 (-69905) 89688 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-69905) 89688 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-69905) 89688 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113713Form148

namespace FusedCofactor113713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 620437095) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113713^2) : False := by
  apply PowerfulCofactorCharts.exclude 113713 620437095 338 [(-113425,8088),(-69905,89688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor113713Form12.verified
  · exact FusedCofactor113713Form148.verified
end FusedCofactor113713

namespace FusedCofactor113761Form144
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620262559 (-72289) 87840 := by
  let classes : List (ℤ × ℤ) := [(0,23), (0,47), (1,0), (1,12), (1,32), (1,44), (4,15), (4,23), (4,39), (4,47), (9,32), (9,44), (16,15), (16,23), (16,39), (16,47), (25,0), (25,12), (25,32), (25,44), (33,32), (33,44), (36,23), (36,47)]
  refine @PowerfulCofactorCharts.empty_grid 620262559 1038 24912 (-72289) 87840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-72289) 87840 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-72289) 87840 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113761Form144

namespace FusedCofactor113761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 620262559) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113761^2) : False := by
  apply PowerfulCofactorCharts.exclude 113761 620262559 338 [(-72289,87840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113761Form144.verified
end FusedCofactor113761

namespace FusedCofactor113777Form236
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620204408 (-2385) 113752 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 620204408 1038 24912 (-2385) 113752 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2385) 113752 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,5,3,0x165e211e9b,0xe3233109c007200602c25a81f90817c423ac40120412a1130000069c0e2957c0888800831374c0c043e3693949442943864a7248a19593431021220130400202cc0208a100ca9a205975004020a07001129804900ca4400702820100774d022ca88042882019a0200106402242046364d4c289272930e14a11494e4b63e1018197446080088981f54a3814b000006442a41024031ae211f4084fc0ad212030027005c846626389a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2385) 113752 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113777Form236

namespace FusedCofactor113777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 620204408) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113777^2) : False := by
  apply PowerfulCofactorCharts.exclude 113777 620204408 338 [(-2385,113752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113777Form236.verified
end FusedCofactor113777

namespace FusedCofactor113809Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 620088146 (-62609) 95040 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 620088146 1038 24912 (-62609) 95040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-62609) 95040 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-62609) 95040 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113809Form160

namespace FusedCofactor113809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 620088146) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113809^2) : False := by
  apply PowerfulCofactorCharts.exclude 113809 620088146 338 [(-62609,95040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113809Form160.verified
end FusedCofactor113809

namespace FusedCofactor113857Form31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619913855 (-111935) 20832 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 619913855 1038 24912 (-111935) 20832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-111935) 20832 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-111935) 20832 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113857Form31

namespace FusedCofactor113857Form104
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619913855 (-92225) 66768 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 619913855 1038 24912 (-92225) 66768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-92225) 66768 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,5,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-92225) 66768 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113857Form104

namespace FusedCofactor113857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619913855) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113857^2) : False := by
  apply PowerfulCofactorCharts.exclude 113857 619913855 338 [(-111935,20832),(-92225,66768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor113857Form31.verified
  · exact FusedCofactor113857Form104.verified
end FusedCofactor113857

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table113665 : choices 14208 32 [113713,113761,113777,113809,113857] #[5,3,79,23,3,5,0,3,7,13,3,19,0,3,0,5,3,31,0,3,5,67,3,37,0,3,23,47,3,7,5,3] := by unfold choices; decide +kernel
theorem exclude113665to113921 {b k x y : ℕ} (lo : 113665≤k) (hi : k<113921) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table113665 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor113713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤620437096^3*113713^2).trans z)) limit
  · apply FusedCofactor113761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤620262560^3*113761^2).trans z)) limit
  · apply FusedCofactor113777.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113777^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤620204409^3*113777^2).trans z)) limit
  · apply FusedCofactor113809.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113809^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤620088147^3*113809^2).trans z)) limit
  · apply FusedCofactor113857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619913856^3*113857^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor113921Form164
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619681658 (-60129) 96760 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 619681658 1038 24912 (-60129) 96760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-60129) 96760 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1889164881ca486004401c5248215a402604dc8000b8189e9401a00498e20cc0081cb8082cbc2304800312a000a0612650004154e310500206112a1241680020286c50a822e380c6610822e80650811201450012c08110c0250466000b89410a90810414180841483a03919042024098510a008480000000),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,5,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-60129) 96760 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113921Form164

namespace FusedCofactor113921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619681658) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113921^2) : False := by
  apply PowerfulCofactorCharts.exclude 113921 619681658 338 [(-60129,96760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113921Form164.verified
end FusedCofactor113921

namespace FusedCofactor113969Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619507653 (-113169) 13480 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 619507653 1038 24912 (-113169) 13480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-113169) 13480 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-113169) 13480 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor113969Form20

namespace FusedCofactor113969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619507653) (cop : x.Coprime y) (eq : x^4+y^4=b^3*113969^2) : False := by
  apply PowerfulCofactorCharts.exclude 113969 619507653 338 [(-113169,13480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor113969Form20.verified
end FusedCofactor113969

namespace FusedCofactor114001Form95
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619391717 (-95951) 61560 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,9), (8,25), (8,33), (15,28), (15,40), (20,1), (20,9), (20,25), (20,33), (23,12), (23,24), (23,28), (23,40), (24,1), (24,25), (36,1), (36,25), (39,28), (39,40), (47,12), (47,24), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 619391717 1038 24912 (-95951) 61560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-95951) 61560 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,5,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,5,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x802320a048a66d210309000001431428211601a0b95009a20c22422968520b05a818541018880141000b4006546612c32044042120281082200130408ae680418d050708000314000b03000e0a8502000012228561e0a8014200125026400060080a04844b00401d1c1006099004ea40252a9341086038000153a31192a2610a00000013140e2877902281001005e0880d0d3605517004c85c003285084dd80a402220286401005040400180810040e6059920a020280de808a124af0014c5044e4190600238647410d0083984131a82010035a195080049004a82c200041200442886020808104120c220080b104100020a481000e404201c2002711004c8c04ba00a38ac00892c61044400540800234068808890040408402880000403702400151602210008265076c4a40210024203000302281429200440084900099c04000808480816410252501938100f2346b062400b0011022884040a0c54418081e860a44530036600e108000c2b50000482409e20c84d060800c10c4084a200007321a8c00ce010c008048403400620290621400100480c000520c04c00668a4b48c08204080004834c004445d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-95951) 61560 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114001Form95

namespace FusedCofactor114001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619391717) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114001^2) : False := by
  apply PowerfulCofactorCharts.exclude 114001 619391717 338 [(-95951,61560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114001Form95.verified
end FusedCofactor114001

namespace FusedCofactor114017Form76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619333770 (-102465) 50008 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 619333770 1038 24912 (-102465) 50008 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-102465) 50008 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x6a4920834c418446688681d600058094a2308311e604150033151140a054891c82242064aa40780d24105015c1502838513828100c931990120a5094c203185335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x52040218508013100301424a8a24680c5008900462c0c0101405280260882060153022101018a2006039116180404520520620a2140240e0c0235a101123428d1000117810480114682989e20020064a0ba6000203380418000981146894c14413104904782d00a202828c048484051600e2c00012001a02d1800c00480040162461a00cda8008c0129104248944200100c0a0c208160420208c6088880000882cc532c2d10008b00a10280031664105aa0583144002c50000861a2194410004405c200051011222840680d00a021406408640824040143115b28000388104328901eb0214430802f430220a1321028724808a52c306a01084013800e0020000f86c20c058004c8490088008c25f04050d2085603210d1108c108b022571011010a21215910e0611404121228188201038994210249ca238480013804b601b020100175328c1181a001822000012c9004b4120700a206064ad00116500556a0000013100205808402c14322801a04a3088801b08010088360660408061a4952406880b1214002260040600b4091dca130809c08883120620b44d50801328600010806310a2dc8080a008c41800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-102465) 50008 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114017Form76

namespace FusedCofactor114017Form119
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619333770 (-85695) 75208 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 619333770 1038 24912 (-85695) 75208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-85695) 75208 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-85695) 75208 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114017Form119

namespace FusedCofactor114017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619333770) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114017^2) : False := by
  apply PowerfulCofactorCharts.exclude 114017 619333770 338 [(-102465,50008),(-85695,75208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114017Form76.verified
  · exact FusedCofactor114017Form119.verified
end FusedCofactor114017

namespace FusedCofactor114041Form196
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619246874 (-37209) 107800 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 619246874 1038 24912 (-37209) 107800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-37209) 107800 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x1118071010bc191340122a900540103c90100901823248411a0580011902030808550c841560000e10820440c250c4480420109e24000a080a0900c800284207acca0),
      (29,26,6,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,6,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-37209) 107800 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114041Form196

namespace FusedCofactor114041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619246874) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114041^2) : False := by
  apply PowerfulCofactorCharts.exclude 114041 619246874 338 [(-37209,107800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114041Form196.verified
end FusedCofactor114041

namespace FusedCofactor114073Form168
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619131060 (-57625) 98448 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 619131060 1038 24912 (-57625) 98448 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-57625) 98448 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-57625) 98448 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114073Form168

namespace FusedCofactor114073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619131060) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114073^2) : False := by
  apply PowerfulCofactorCharts.exclude 114073 619131060 338 [(-57625,98448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114073Form168.verified
end FusedCofactor114073

namespace FusedCofactor114089Form92
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 619073174 (-97161) 59800 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 619073174 1038 24912 (-97161) 59800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-97161) 59800 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-97161) 59800 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114089Form92

namespace FusedCofactor114089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 619073174) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114089^2) : False := by
  apply PowerfulCofactorCharts.exclude 114089 619073174 338 [(-97161,59800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114089Form92.verified
end FusedCofactor114089

namespace FusedCofactor114113Form212
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618986369 (-24225) 111512 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 618986369 1038 24912 (-24225) 111512 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-24225) 111512 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-24225) 111512 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114113Form212

namespace FusedCofactor114113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618986369) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114113^2) : False := by
  apply PowerfulCofactorCharts.exclude 114113 618986369 338 [(-24225,111512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114113Form212.verified
end FusedCofactor114113

namespace FusedCofactor114161Form44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618812851 (-110289) 29480 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 618812851 1038 24912 (-110289) 29480 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-110289) 29480 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,5,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-110289) 29480 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114161Form44

namespace FusedCofactor114161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618812851) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114161^2) : False := by
  apply PowerfulCofactorCharts.exclude 114161 618812851 338 [(-110289,29480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114161Form44.verified
end FusedCofactor114161

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table113921 : choices 14240 32 [113921,113969,114001,114017,114041,114073,114089,114113,114161] #[0,59,3,5,7,3,0,293,3,11,0,3,0,5,3,0,13,3,5,0,3,0,71,3,0,7,3,311,5,3,0,11] := by unfold choices; decide +kernel
theorem exclude113921to114177 {b k x y : ℕ} (lo : 113921≤k) (hi : k<114177) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table113921 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor113921.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113921^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619681659^3*113921^2).trans z)) limit
  · apply FusedCofactor113969.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (113969^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619507654^3*113969^2).trans z)) limit
  · apply FusedCofactor114001.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114001^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619391718^3*114001^2).trans z)) limit
  · apply FusedCofactor114017.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114017^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619333771^3*114017^2).trans z)) limit
  · apply FusedCofactor114041.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114041^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619246875^3*114041^2).trans z)) limit
  · apply FusedCofactor114073.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114073^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619131061^3*114073^2).trans z)) limit
  · apply FusedCofactor114089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤619073175^3*114089^2).trans z)) limit
  · apply FusedCofactor114113.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114113^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618986370^3*114113^2).trans z)) limit
  · apply FusedCofactor114161.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114161^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618812852^3*114161^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor114193Form63
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618697241 (-106255) 41832 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 618697241 1038 24912 (-106255) 41832 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-106255) 41832 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x408082554561480005a35023468800456020e308a022041c24200f0484c8105c064984481148328800c520c812dc04a00480b20a0a400ac4849014840c216504e802304e48900009c8117032050a0500c84200540812501bc07404b428a02c02a0204a3148511002100350a0141f40200a10c4641b3014481409030a6c115422000991a82002c8940445320685a8c2045000ac0a110c2c36420203cc0704060184040800c8e031b1810218184728060510029b0884381120840808e4588182c42928e4020a4202001203a51a5910033be002210048809180cd02c80406406430224082646701240041092c381146980019d08818000c0bc0e00366a8b11022086010870408100482cd41928041620159802510127020a2d0210486b0d4100141b22802180191605900409e8210262831c404c08c20166400209244824680585112208685004c3880159641019143440841a8020086844962069100108085a242262c7000971201a08627140a00054003d2c210c2152a90000042c23958d0801c084008d190380854014c30c010a90111c0cf122808052105a40868010d10c2240a260232058a0b0002c1c6022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-106255) 41832 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114193Form63

namespace FusedCofactor114193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618697241) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114193^2) : False := by
  apply PowerfulCofactorCharts.exclude 114193 618697241 338 [(-106255,41832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114193Form63.verified
end FusedCofactor114193

namespace FusedCofactor114217Form211
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618610568 (-25175) 111408 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 618610568 1038 24912 (-25175) 111408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-25175) 111408 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-25175) 111408 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114217Form211

namespace FusedCofactor114217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618610568) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114217^2) : False := by
  apply PowerfulCofactorCharts.exclude 114217 618610568 338 [(-25175,111408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114217Form211.verified
end FusedCofactor114217

namespace FusedCofactor114281Form109
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618379589 (-90519) 69760 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 618379589 1038 24912 (-90519) 69760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-90519) 69760 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,5,3,0x4351b2753df,0xa0174818180844a001b51064a285800019c0b298c4800a00c04044013190440440b1e8001722c9018808650441625060b0848869000850009280b16050060c0409003290aa30000801d0055828208115a42400006624204c08409e1308900400b409d31034204f20c01087120030810020c23100228040045a11c98b1428110800682012004490c12222078440d8802a03005880004888a15015a0a0709104c8a608420904012018c222020802001c3c00544200a20a00c2902061d49104803404100030a882c596410088040a4a87102c0010c0cc480700c50042952104800010d30e800080840052062500a032900208a21080a830b00938004d2000c5813004400260240140b014400c08218404351b2753de),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-90519) 69760 1038 24912 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114281Form109

namespace FusedCofactor114281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618379589) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114281^2) : False := by
  apply PowerfulCofactorCharts.exclude 114281 618379589 339 [(-90519,69760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114281Form109.verified
end FusedCofactor114281

namespace FusedCofactor114329Form100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618206496 (-94329) 64600 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 618206496 1036 24864 (-94329) 64600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-94329) 64600 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x10439c20da812056e0042006344488b2f20004f5600001a254422a52530329385060a1c550c2a89802401811400a2008264100613321894200428069325830106080b403300bc05c3a03813332068409021094000a4040660200123120009c6390608408410144228029601a5201606800118062000000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x10410270008011ce8015296dc1288026014c40210080080651ab1281228200181200476255228a00a9a0c3503802004412010802c0c0061240012201341b2191809050120003011543000804011910100204092140111280110010c078e8141501145a031e1082004e942c2c01849205000c4084c34e10006810288402a0810012860020740012945008b5c066c02804ca461a0428c869958322208484d0063c06c6004e041000324414b28299870288ca00001d91cc2600090143108102000013d044b081514d0461022201024dc372100010268440010408100102b1807411c0b44a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc0030a11234650808207884ce42106410816110ae0204825c50a8208019a5c1084210084077450001514030108645640e480e402841350310044e265080a0831814c1350810061414053278008900015159881c53400454881300a0d088b24000c8294343a085412600b909110608820810519082f024860020c5966143102c0a00a04d120446481305081051ac41022a1290483920bb000101400023ec070c8c188a0a03423248b0005000158198d300840021b60b84029852020678804a54548012412208802db0840402d0aa805c60a4011200178460068c54b0061210320134e080584a0c021023b8120063d0883000610681ca08c1320805a032416291027010148316500c1024408185b097bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-94329) 64600 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114329Form100

namespace FusedCofactor114329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618206496) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114329^2) : False := by
  apply PowerfulCofactorCharts.exclude 114329 618206496 339 [(-94329,64600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114329Form100.verified
end FusedCofactor114329

namespace FusedCofactor114377Form221
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 618033524 (-16695) 113152 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 618033524 1036 24864 (-16695) 113152 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-16695) 113152 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1a50032c02a88820110c4004100060c14114346121a82070081014210e8068325540000a0a08409240100450303e420a91416442c25446748209a10a0045020204b554108c18200745069c41213f08a0064403a86925100b11391c400000e9980031018000844c881202400002419f0d018061000c30412325902990bac4a50202075c88148030200400603c21241042010125050020040800880199188008c2080220c7c018a4090082481200221502040815c0005200099e019210a16020ac9b8022003801a0026080e22b30002428424229870e42091c8880112cd0100942940035883a3ee52),
      (47,1,5,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-16695) 113152 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114377Form221

namespace FusedCofactor114377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 618033524) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114377^2) : False := by
  apply PowerfulCofactorCharts.exclude 114377 618033524 339 [(-16695,113152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114377Form221.verified
end FusedCofactor114377

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table114177 : choices 14272 32 [114193,114217,114281,114329,114377] #[3,5,0,3,19,0,3,7,23,3,11,5,3,0,7,3,5,79,3,0,43,3,173,13,3,0,5,3,7,191,3,5] := by unfold choices; decide +kernel
theorem exclude114177to114433 {b k x y : ℕ} (lo : 114177≤k) (hi : k<114433) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table114177 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor114193.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114193^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618697242^3*114193^2).trans z)) limit
  · apply FusedCofactor114217.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114217^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618610569^3*114217^2).trans z)) limit
  · apply FusedCofactor114281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618379590^3*114281^2).trans z)) limit
  · apply FusedCofactor114329.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114329^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618206497^3*114329^2).trans z)) limit
  · apply FusedCofactor114377.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114377^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤618033525^3*114377^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor114449Form65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617774293 (-105999) 43160 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 617774293 1036 24864 (-105999) 43160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-105999) 43160 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,5,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,5,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,5,3,0x22b62183e7b92bb,0x4000241a6002220cd14969181040840600029060260040520c4280020086004024201a00300e643518019c020060862042510004813c41909a0c104000615a8000241488a6006cc01c25062a20c040f430160022045108080080791a3583120102c8204a4a032704ce020004042408524008801092001210180018114084ca0ed894804202000a8b01108004805100000806e0434404448020204088800a81000468051c560044963084e22009918097408007202100e10001620820004149040408209061100408240088510c04000248025416100350402006b432a13a0868041cc209889c8320c00470c84509257800a628332414040501bd0000c040802073024050c80200a0809428426ec0520110aa2e00990b80060802f04406869b081c50ef20450201130850000000988700002a7462325520129549a084303a38200c132009c04050242258020040024a04c8000c091142b0f05400a6001c150a04000038400018a0005808115cd00831a0a090140841100098a8cc258640880844400a08005a00324160b5030a820304d106112114b42850422c034172a108184800000a18900464140914cda5d49de7c1846d44),
      (61,14,5,3,0x1713e6940a59f23b,0xe7226d485d18928ca702294b82198846ce8c9c0c0aacca844f81fd4b0e018ccb47820e69d18227060e8cdc12c08098010817e2ba158472953680c65808c0c6aee0b48f80ae841489160a04ed0495490699b211a2c202df24c22cde04802eba8a6d92f07050b49c58dc3542e44b5420dcd00f9faf81005019ea8d8965265807c00c249c469d804cac8048730c539205d9ca24799ce31414c3420e25a220965958da1e5821143b5581605c11614acf20021721ddc08201cd20ad90c8c4a7b2a79cc597440800620ed0db4a4045aaab231f1154a0303214f809d5082b0a04e686021429b1944114c6ca142030b390286a0855c80f9426060295447c626aaad101296d85b82300081174d19cf2a6f2918984da8259c02081ddc274200279a943441d0340d56e14420d3c2d8d4d348222d23821619414639ccf1229cdd024e5186709009a9900dcb11c921801f00d325348d8abcc050040fafcf8059d82156913a1561d8d1c96850707a4db28aeba00903d9a21927da021a2c426ccb04954905b902834489410ba80f89683bab181880d3180b654a710d42ea3f408400c8081a41d98b8307220c5cb3820f16998c038695fc0f910a99aa8181c98b9b108cc20e94a207298a48c5d095b22738000000000000000),
      (67,7,5,3,0x359c281ba27ebc653,0x88068408c208d044080114e5c12224320120503068aa92218408a6d2001c02000648309c028c106c280880000c64088245ac824e2010006087f04c600a1840ae802c00403048418aa081256010808b10200c4186040842b0a086d0ce0c2005249c06240917213831004288a0019e280120480002a9304c500a040504212980884c5080101221040000464cc0522c84285040998a844c08188420809d08a016a12ed8002071008001068004003090fa4408c805410161102991020241e240030100700210068a2428a18aa8024d0290000426201a94400180848008514746b004c509a01082223267081040048908427a08405e081028272400592029203108cc0b0a4841009184253ec4040980822000292830a41e1004761942428001c3004240005846380064090486042c124080310361003410d281c402008c090f9498800044055870014181720002840182b014885c18843510111ca08628a2c040420c112080a4016a0d6442a1360e0001a6806c0328e009008d02a006da4d02220080d6406028401080071371142046590800b0418241081488890a04621280300234e84c0078844008ad89412900a981316098040c12aaa40d41a400410440070a88102c408d8b602080080840618080015005313820a4088178e01600690907540184a81426082004114584406a011e01081b40002100d30a148093088c980881083440928050043987c130908082402ac25090051a00a8002021026d0800c0680e8a84c0104813ad0000000000000000000),
      (71,37,4,3,0x1164729716b1d977f,0x12835a44072c1010840b866805914490300c02142820042d8c533080cd483494428011605191b008609b086050080629b02c48868281a10200048262140c20c80852711040859bd048409801146240e40a1121e381650a004a31000801a328a0040102284820340e614720110a90248054c0010821460b02048800284c82441181237001318480d048006019a4b6281324100002a230415180984a1208416a082248f830149a10105000ce09812601540d61200320843110009c2607832022004008012620110e20101802020388042e4a10c80e8208090026f41538810c200109886c410004913539020502008d2832400c2130140047200c8084200090c1b01fd0d2428e90100183c08d1080c98801480010401a4000f1a218628b8808b00190401480400440032706128108008104400959020e40019301600841ca32442106406a160600232d408c24b240d54085088c1009502110020862820a0050dc8841688b4020d6c0050011002003848080050420e81290085404a0a511c15614001d4005240004852e40b00008c46444c4148400a1010254065403402112052044002205c06820102e7412461010a65750300306884088c3a02004947a08aa0200340901804a2c0800810041486088002213001281d028010711056128862013a02040125241c1400804980000580e8305018200cc08040e20359c70c02840b28400aaa810410400e181430a0100d10410a442fc4132f104208000006110a051018860005041c04401108020084c998090a20344b00a0220760000c8130492091901c0480040cd20000940008422a8a14000a5000a109220008524150085ec00c00200180308e08102103a080041000000000000000000),
      (73,35,4,3,0x1eb22c742790b8d135f,0x1e35380082303280114578146c370000090895268c0905101f20411044550004425942165c8110065000a00000404c105ba9600184084c1001102080012002110060ca4cc42008a0cad670280ca3022440066102240400005044800404298002800440000041400e00c5171186d024030000090102040204000824040030090802820010010005100480205003433043c362c004600802803000840c50742091800141b0b1a08105b1b00615112004009810c08240000031000400021005006040004091850000001151401178f20a42041400c80ce8080b50a2894c82067436008cb600021840081420008000215c8559012008330130804000280102184200858104001000000098081100108808040082002800108800018160282810806e8028b4629401000504082012000200006850000300801521c59089802c0045a34044005cc01a29062da304a2c019d00110162d1001a00c884d1c25400806000050b000020002402081050004014a3168a00bb00840a0a0340c0000884000a002080100808840044080c80000004001040d080210c20400a0001008640660802404d509d42000080021408010c2000369880361730209948a28568080b98098014102128278f4401454400000050c48100010300500420001000460000012081840c80100244543006c6d04082c686c14000c48217051810800600a008031001a361e10661600502009004500040040020a008480600101208001020102040480000601205b0c47451803801410000011000a000ca10100091050000101220433001122062980a0735a98288021199298300442002400082044004190810c0034aed04190100000280053004409d34214d21100055110441027c04504818b25488480000761b140f514400a60620800e563c000000000000000000),
      (79,28,4,3,0x130b409e755186fd2f37,0x1a40bc892464034008000b4c1002cd5040610412040444080494040d878888c518500b00800c50c0440198cb24245880410c209800181038a04aa000404e1180587240608062c040701101681980292200282d46110920063208121808a16140584584462c00020b1411320620d006a0634008222340008014d09a101028b01a88a01a8218540b0160002ae010a00007c21280049404da2010a0b500032044c000880252400b4933048480208640045b1290801c9b214221880a06048a40890409e00848e4001a00190841e0c184b132909c04d08282000e02004290aa8a458330c000005120021646029c0510402088c44c8a550015208040800330738041e6260002149a1123c1010208c844228144ca04014002218108500998940021844efc02018264000008243894cc14002004141c63102298d1440402830020902a90784802010382189258000022c86082822c62421400d80c20008f0810401848a2848260810820982089072800c4824200a1704167040b10644314320aa00131000030ea44102048612a1801000208029822a026233000ab442800a14922c09003082504808a50cc88050661024150003a510241601300516a200165420808b006c3806c4440447c0c0191800840038402080a110324a8000c819482b414a310065181002030220c88c0405098925018fb0948008400b148004a82b0004800aa0f071010b058012006451910148202a8048110c14601468a004002246a60026648786210180404c8011165100a240828860c200024a4a1608900401300a41053c0400a9640015000121a5c555000040021412408b0aa0103200ca004100740411850d801b86208820181e2150081209c0d010804066142d1002f22080c204d180205800c2041020444c102b541b00147415a00802880a4034269241b40200220001803900024d880681c042cf0142c120401102052908d00848001187010752242210830020b4030c01030868d41b9c0000021804a862041402c08618a0880240c4302014c48049a0e8008442395800b28421102100022901ab61010058390850400446cf4bf618aae7902d0c8),
      (83,64,4,3,0x26873a80b1372fea31e9b,0x194e04008048066c08055480a3011c4a901900416033910402e810005043443510210100d51246064b032410420220112219b0c200f2002031c109c120019410200d0904d65080624504104a00089a5628518081d52d311003c100500024a3425c802081c1181009801242901311414708265853001132838883c040224000405880f88050f21408404640152d0e1200320300c4c44834008d080e004143204b04206210cc092a4251808bc4188020180d0004e4b928000800588d0c2182201d0005216200e102f0234004a3048021444018180003a122834271e163264067000034480020a100bbca4120400d02210020c0111500dc42288a5410201890485cc2a8300401b5850a26284418000a8801a5144100cb6100b81104c84b6400e05a00060a100b89101304f28828404060848d040508041be06d8c0440110a513470088180c60700426144008524810012c0588884283a211c206030aa84188a048221319818188081602e28000a06cd51090149001031020184c1567c40003004c26881ba4601214212088408950500092526940510042c98108255410000f0037e02a08022d008d082018c0602860804162c4a16402022019404083546809822c080684001205a618a46b9500084a600d224014007002415001030090b44726c185e61054108000010144c010f009d0080a44469544a4000d0110c0b0464810415608c08201039c80308146928061481b0019445662a0ca000820241411400e901094329480014059008041104c02c80d07411928001058300a9026884584001046608294805802240d3a8032000080ba958091480043440083c9000c41430102a801c190ad83108000826b10441c81834b0801846a1261022024231a0126202c28c8080820c0002415b06013e044905220823c58804310a502080101016314413117a84a43507c889008048042048400a02244980b2218a08f01001448234818988232030c0b140080620b22970101ab04c0004a0819d0b5a14000482002e1d420081080282a8802c01a29300842c028e0b0090830611501019cc018600014a8111428830a010a420921332823180201040499c2a20806566802102301054165010448522d0453000e30c41a3503000160e400248408504882c501313400603222040080128a5e1105c80107102c4321442d10026873a80b1372fea31e9a),
      (89,13,4,2,0x1b3c3b902a6b59502770f37,0xf0d000b4090240b4002c3d17481462880011462812e88000a08502ccd0284140000045c4980a462501923a20200a427418d02c60b90940182880023108108c400114100048302622111903048002020c8454a49252a213040708bc80612030121804f44302281b0423a5c420d8144082011610f44c8bc21a20105081303808000101c0c810804cd01080048004202cc8008080a49003c009250101040480311402100a2300480982098236120486c419041a67041404894a4480a08399c0109354b0000d2ac908038000a0e044618881c1400008a909120079e0048909512582a00b26084193401506982122a84245a24215448418a39000210804210002714040108041e8017820108020027900d4244890ac0279012004141c420042382820040a0e800022805100005c142810003082198410c00081560804000614a180008041a48004320203c0404c200123380580002001000068073058210a385801a1c50841a2d80420401400a00810806c270d48240066002412b0e480cc04a880000045480cc0140028c2326964c4314002a08401035023102b02008400a0202011a8158804040501010c2b934000b2750c2024ba1110483060c1208885d202455021080042102a89000c50a193880011c9850a3080c81a86000000185604c0320308430199980c210c04f901842180cccc0610860270190350c00000030ac0980062850c9c40008e4c285184048aa042100084205512005d088824183060904442e9202185726800164ea18404850101008d40ac4020202801080206a04620560401080a0014611934b26218a0015019809510000008a9019801386a412003300120958725b0084080280140102100d82c10851c2c00d0e28420d16700b000040020000d00e624002190101e02026100092c1008000c29430001008354080018410cc208600040a141d00004500a20000b82810020a0e2100211c141002004f201a84891215804f20220084020f400bc100840101472000421008420004e2841091542122d1210aa2420cb0540164c108326802a0d24548489003cf0024484a89000141c088c31103828000600849aa58000695648401cce08280912948901410732c104c11b090243620c820d809006228042014460090104040524801e00492808080099a021000900084059900840981c04000080e06408404022c21e899178434402081140d8211d2e2106c0a206117900c24060243009e8870106422a5249295109820300090604c442232060900041440011884084620008a0801484e831a058c17212802022e24c05231280c91d1010001410a0599a0508280000ba40a31440008a31409745e1a001681204816800587a4c3c46fd594a6afd88f0c8),
      (97,95,4,2,0x1eb628b476067981b8b451b5f,0x200008881aa11000a80c080008180000022301038007111040082ac10410902002a00200280108052a000000a80818180608c00040710626802138000248002100113360040060042808020201826011884449820011000006230002441b100a0020400a082220040a2282500800f021a3400020086a0054040008c04039400010020109882838e10000801004a000048412412468200981402104004cb100090a02108090820f003008800480b2206264890010090000042480800a2808501234040c8080000500248c284a384000108042202132012098101001b2021a80340801034008a10020015600b2251014c8800008a0250031019080c80202a4400000090140204008170e42180c0010800c0052890a720100190015837004000000830082c10400128000c0264824000a0418c0043048518010008380c2003803085002010428800314060802012403b800102c0043080c622140352042001020a121a082024900011c10120842200c024840124108200810022022000240984108212880040012422080204240804842804021c30281220082202a4480009006104020160080486090082820040920024a101800190610608040840ac580410044800205141800388511020234003100c0405034080421c8b024208818000886c65200011410410a204080040052a2b1014a09031002924400201426208110040342200d40800060140060008000020009ac02a4c02012a1421000009405029088460500896202080621a8200148000004492002083821001e400080050400000447003c5402020151e007110000010500080013c00420e082002491000000940020ac230082023488050310884a050148000042142a4020192a01ac80020000080030014030000815802216010044082321402001124a0046048294046a2a500100081022841041440002531b088000c0882120689c210081605010180460016202044508e000c1450200091004100d1a81081008304304c000c042920024810020a0804830900803402010430048000912a0220802240a061c20100a10900812102008221240010008a4208410c8120002202200408020841240109201802210824041c400049202082c242820400210256014223180861001a04000ee012402008301460008a1040200508600e002180e0800400c5090610018c102800120932018000a4001041a08060800000100760d4004c0040272848a50018008400180c21387408010201404800000112a020098084c046005202880000899404522680354002004288016040081600ac2026c004040c824026420221008400010e290a189200500000809810162405080a28008092100000480400489323022680900088060078208480842028480046990010420140c8020b124124109000029004008000438e0a08c840200400014e010188001015002b0802000162c20780080520a228100222082801020028046c11200062300000440020c91108c40320c02020080a100300100366440042000920000e4200b2304701000188300c0c080a8000002a5008400a002002a00204841041aa080104447000e040622000000c080008180a800442ac0888000200000000000000000000000000),
      (101,40,4,2,0x1391b7f0d30552a832c3fb6273,0x1002270100082201866413904400a922038500e0021d0f202735240246800262112368c41822102050082002231420059065400085b6021082192021a006020880261ca82498000440028983140004322cb2c408281948a820d11222208a84041c0a413720b088041100d00082100e510c28565400340000086b2ea1c21130530484a1d5a8200808002d62045ae0c12401403200118718c09091941100880c188440015880023c00c5030440048e08412406904d81019f892580402044041020f30021850022106060a02064100c10400204c8629206408114c0641c2b01000f6603844010050248202b8121150103083a8201100180142a0040d4064200220098040616123158400ac081ba40d60a9188080000000188260910881a98042084400081188c008482820002852a4580e1014220840043800804c60700100326001a12947382a610580034abb04406103b082222604015628960e002908a02929800c4c790012ba801004822982246008c009202ba804b205090020626e1060c500030108008008c0700a004c16002e133e08680144201260845007902002cb00020694225848844a01a00193485103164885805c2e12408104850062e4038240034008b2800421150a8241084220100002bc04801011114ac38022e004ce128c401a02270198240a48a10d158060200d86a6510525140301131988b008e414014394004008f448934250065284240653880440427130088010818e800a4220214480090c0400eca38286a84802d9350001a080028c0006230420a1147016c0b8310044520c0b0048494c64108081840050805a800224811e27c0426440229c0338603045008014c10020800a110c45090076242d116051004503445a1237004851184428008200419400805106030e601ca201132101f23c40922000ad00850010c0808413194909006818251100460e81b4071442821062300018a00082c000564da0090ab0a0e29b8010184800914202212800b8c0840088064721011008e5301210a530052164891788010014e1401413880688cc6440601452504532b0d8020300d458428928120cc072202c0118a4399003a200e1a944440400901ea000040221084120a854421000a68801600120e013a30050904081243a1d00d0893460450964c002c02910890d2214b0200069a00204f0051083240211400b083e643a00341900280701880080084060005183043b230200485026900aea02480188031220ca20900400aea4004f191800ca4a02884a0038348a35401032222086e04301106ea96000d0432a0e714a42c00326004007031900800e100108221404380d12a50a00020a09080188c4080011082100cac0884483208c00000000808c4a835812ec081a8010d46243430100c80220021301581002a1400c0044020ae086040544240ea02092050040110e0337800406a1c13019440813024a309902001041804130202830304220050c2006782041011020100d248fcc040d904b0124108389001106051801e20008d4001108c1808804414c484818c70c400260140124183ad10235a000808020ad5c2909065064421c2ba6b080000160015350a184538042080058044100886827641281c1010a882222445820a894c0a0811a69a2610001460c8a00110000c920a9c320088203002c2024c20842036d080015304d0021462200208050204220c118b6244232000b12012567202785c20038050e0224a801104e41330c02208004072200400000000000000000000000000),
      (103,88,4,2,0x16380e9115bd964257768fe397,0x4034091441a424402008202206180805120041211210034610089b1d0e030e012c9800284c022601c082408011038c0a0090012814003c08b084050c92894c57026965a1510056200d2854020360100c210100130080c848900b9402a1780062041020c0000182384a40424200062011006405044009902820877020c86d08ca9520681480400d58d49028a8720a0614413c9364099901020013800228004044811aca002042b056800120007824092021800023c0281580046404142004010c0d4910800644291540000014a4020234444000014021002f0582140f4210449080100e1804088008209020008c110e50465001009a90020069610a2cc02428623589302003e241302013a974282119a4289c6081126022300a82510000b0040914508906020c07014420b4a19010810750410596b024022005e28068028840000a8480a22c2640000210081232c00822010488849382d0da0882a1e9146082000304a00000154206a6005260006008204e0401610458008c420111480000903c1028a9ca6a9846361810062005006098c901004000001498320c410318890808000500022009441a4c0006059010123a8008a002019c00f50018001a05d40b7e24210080553a04a100181061204000264445908c80e2a20602095890802e08c1080e08800040d00121f5b1a89702d40810001009382046692800060802344b160388e41400a80140109202038a0022a443050086a2208fdc0630030580a650d809842941020a101caa834b44120642c1503620420981880a3c02594254028c0253300e002020804f00021028410b90118106173410d00c18942302d44210900e88c518448149a08b22c00449400030222000513480225624100224240800115404622019006a4424070422339019a269004200c40424508616922800002b231306a062145721212400a020062c8029a2106060423241af402400108a283842110500884163011014004004888802050a324608022886e53086083ce400c01600083b041c00008a1480084860804004002280702a2602123140000040709006a80181033064840a030100080400252cac106441d0441e4641401894051e0100c0200a11210004216c1202314140d861a00382003808008002500a8998b29cc0120250cc001901404243004020c80800a2192eb7a1520140041884a644203082a220001420334100030001a4a0c020308374420f04043e1e211008a8dd11228aab42080201c44ce9182000264f5070e040414000e000911b05c6001844010002d0a28601302f82cc12190046023612101a11430060d8e020d42011408228518112764c24610e8020045400485029804000d600e0704105582d6108a2320545093511c5014440c1152086f112000400b661000a0820400485300912169c4926c08a0002b4206a0848000584751148082000c020448310020046e022011002032248843040046114080051021a40503aada8110a02c01446840ca05dc100028d044a71c182422a04084494130073408041e83226612e2405304c000a94002bcc88988d90479a12010c021430a450a000960815244385800d14ea29204002642d50020c93c390043b100d4032400842206900008234120084022408408032f5800080a840040200130024829600d048e801a034891707900328d908027404203807aaa2234a00601a040920418820f6406072930368102050214600940384808090006600101049908288200502060c8c0461fd530430e20430018084240410818888040c1a06120040a04e104d04088629fd2482410203020296e49010a4b2021f209000000000000000000000000000),
      (107,29,4,2,0x27816ea9821633397be6a897e1b,0x4000400880e823051010099024844116110a1075e011052811b4080405241000844c4c00022a10a8005c02082604200c881a00240a000d0b425e49480813050e30001c4050c420a5821d6c483411800a8092cb0d818048154e982050045646d000182804328630318c8492000001420220e31284601a308014440a215a04400008100904a80006080126404148900424028a20024482061244002018120382108004a02039d02040418000c0a601860101808106f000a0029020804030500af3102609140008845ed00800004c12d93040008207484074aa988ca18e8024200024103244062d10045400fe08641280a238804285510804160088043800440a22c08aa914904c0181941c22280d80203028350609820a713345560a2091a04802841c035cc044984310304400cc300400084100a44c1424486e10948841100a56075592200884040000005a9400109068642810030f1c022805302d480160040005a6006c018c4108020a808c0524348945504125d028202da4c010182800088480410c0054400600e040021808a081141258494468840028fee000608882105522d842310f5810640200a04630002078000a2218018380a048140400010a00106851a10b00092450e09082025000444a9010000480442a06004268000e0004489802011040006004218c825603101000202e0082b264a901fb00b022892080004429802008a032009b001290a09808304202830580010040c600088005f800e00000a1480120084a0a452580200128010423560109c0401805164a413110a3a04800c81782000302840200c08448008090840e5010110e9aaf96e800d08560642e0a002505e0108820122074008058808010b1180000884322900816c100a0050240044285200300009610c594400028604bc21192400012e0208a6c8c04994032e3182016042226462104000aa80498838740220801000850459020020290a000538a0003207082044a0883659a70021024d623c8002922044098580452a13e13002019000240c0120088089880300010062488a240410511112a39980180324e0c44104201a14e010a7658841030601300949231580a08ca8518a404b032220a20bc94002012108140010340102d0280140000422430211a8802092202061002c7a32c0042e402519910468008852220a00a0880a8408113682c602b48804800a5940a045504106a51069809c100231011b90c1903a44664a400b44042c601001b90780d0121c9010ab90a012212000401a9131004c090000e2294840003100c391928dc086c01a8081990108821031e40d00aba90645646408011c28385521402320c7c0520461c0405044c461950700a014580e00151404c125892790714c32a141800800000060028a485c22280001840014120803012caa30341d4c40001122160801c308004ca1056ec4092a2904150d450810804208d00010880500522082d294c0922a10196c00a0186004a099507c0004000e412000216d23800909c262800900950c88880301841a850086004b010480003020ce22110790e600228e180b10818809850430802040070808200602120cc4202404006680804001098824531804064009010110a30f072b90e200105c4290020025400c06808e0110a0200882028240c30600c000040445890040230308204c285a02800291e5098798013448030800134001008820b8612000522051c01e49ec3262004620684c806260e16003641028988c00510e42042381483128a32b01484184312c828bc320085003ea41104107d1ac03344293400806b1824f000068100128383a1622848900258400408e0009592800012183038110090010001a40442509884200889081041100292028070404000c2c000241000a1c02b115229a064018922512120101abc10246493210000530af060298ac20c5420a48400201020220038030600320c0800350650f90534a800000000000000000000000000),
      (109,25,4,2,0x1752639f4e85b003685cbe7192bb,0x1414030c11a021004004b0901400480931214aa0d0350062e1212020035508250508060090043c000203a84042082148c080202005c00824a011041880001706440129000805706309206870290170aa0010080000454506410348804300468b02a2401d29038084a0c20550888e000082109465941090200008426288106020e100712028901d6545001140cd05040202f90a614a80842001922a280440584940408002c0ab6311c0512080f4001040d0c9700042515570a3a8002200a010322508540208004021807092041c0211800444942422a040180801010aec07021040901230069461a4022141240d1c698b204801940620e5021120228b414006e50094182c00000c01611f8600a11001400808822001900a40020001521e1cac00c014004836901000141103048a8905880807068042c293014c22219d0202821a50c144400881e402b2801022221c00b8020202104506098040030240e8082085000a2a0464a0a009008240228080a1000821080e28110908102018a20a08000c04028a08000441101ec446018068c98a0620000599616a11402081104900250e04089026041090060448982825a4b41806005389e68450828201a1005150820a5068524150002000b2a04c20e0040010823010c8810480240c0042a0a10710854508000180081a0108a40c224989000e1ac436000c40850c000402830b8540610c048102600658824008220e21914840990549000e80651104852234a8a2007830202b54113e10528201206a8c0102422830eb0b200041087241844500033040030115a24410101a08204202c872880820301b5b12414800481900852c0418042a00411500049400249800a8147102000203208c03e48a410a03406841970041212c018040a08581128081001044001204c10124920030015a2a080123a801420d4860190460c14c5010340030003a8a4c74212004f83098040c7008882415150f6864080308880808282c0d154d0834853004058280a488095c4650141a1700742c1405311d48089280a0d010065096085954581a0a080808886008130b7854541208880718100c860f900242171928ae000600160405194183104c03095821400ae240082a2d400600249240419024001104004080a440d0828100c01a42410074c10b016028412893e018826020002047140a800c92001490005441002a100c101a50804c09000941246d6c06020808a709a02102082c04041122d44060010660005110c12708410002686b860a21204018ab024020a5043e44156a02060f00228a96225090445300b80049504c810944c238220801208d300320409018430150e860a0100018508118003611ac380048c922181288402c0800c00008515084704282a10018120090408984062084001003821902a68002000541250b05282085450042c020a08510b3c8e500300c1692d20a0c891030048410320488103852004904408201442b434cd000023028c98b00c03111bc044110000828a01018000828228c02040848440a3808420800428080a201208048028293102a28005082080b8120600100c83051042020200e801c22220400a6a013c088011141852c20a0205cc222194064a1a100b0700808d048a890604414000404b609001401801a9c3c25400020012804c002208808014004428030fc43401800001a0c148053b0014168a202442053823014c0090268cb1c581241422012c314b0062404810420701ba84040080c0102a21214911000c4201c10248700c2010008201508522604028022000ae287554521000749858104001780824501c4636a81a0008101490d01100a2a24c0021080a943284fa02010505981440051535c048a0247004382030408a321080002048414d314842080003888855021829080e04a5c0122a068b100610089604130515100000804002a87404a070b024863075008004a4011307400008c104402920801d00202008189420821010ae020001e1004803008505208556002024243a300560582a942464809001404869001004202c4186014140000000000000000000000000000),
      (113,73,4,2,0x1a75e89ae2121f33e1211d645eb97,0x99c841aaca08da40814800094028185074108c20511114318810167100424a80200804003028a20d091840d084c807c4a0601094018a0ec0c0016500002820090e4884100440f0000681063132020128803080a40c03b380091a006130666100ee00120014c0308c1410a027542e39002c4610939080302c88204789a0600e20802a4d2460080080011809002a808c62043042f3283081a800b486020000822530004285214063490026041938900b2c00174981120c40a482815b4b5a0080106a7b00000580c08920a1e805a3008d24322500912200024e9c88036a12b480440268704014004c84481001540608004324250240184bf060b2000b40013e02294090010011409291004c0060c1003000011184b4412485000232209a1084211400404840e8800a02122012942501a22401402689354b4000030a09c8013005522028400424032008820098010b06c9608000060d612e121829a0606200b082184205008e8870e15090c200394914220204014406a200589800c40085044410811a224ef3c41144510008b001840654000102c29015805008021294003038c30813825718800471830092ca0046484064f4448c94002acb23008222892415185c10120a2048028422499600c000804100406505c0040088cc000a043410040c128021c880201402203800009a1062cb0423864001042288500411d7ea038010c22041050410d0261020005801219264809040082840000a406891001003000c06834018a008548688480083482008800040425286120322ba88a8090580540c8120364200187108403a2421004066000204a6028118022c20004041502e00024901008841124e2124c288d92389020801e140c04008018a008153201000088883421102305c1000084348828510d0410c04810064000041a48023c10a28309a0120001050000b061260460c040840a8942c1cc9440a144f02411522c1205201b05902230041058920a024c1c49ae0829420846802101512b08d609588464210284a94814054203c0a8883106e08a120a400006c0c0005310980080946001020000881112d88010872040c00c0980848d18101043537c155541f656104040c589080c8180180027084008da4440880002040031480800c8465000181b00001282428c3b046088a81e0215014094a90a04213108d4835886a45404200b108214a083ac91c192028248d0410062204d06c0250241a254412079142811499c1a148a8108101831032430480005040002402c860a2841e20092c10000130040901841058450a089610800041d0620442160888800040265408028c00801018143c0082248e24d88a192423924410880404820003a05410100021a200c40a03290200033010042122e0108470c0061360240981500d0480a88aea2600430a52101000088020960800908b09508028c0160b01800600400448b012800010a080104809324c2400d00020432058410504102218400e22bf5c4100508a210400130e21068a3042c80000e022014020089c200a4181004161028001988801001d0530100410080018034c92210a009222824041d0c541248a220806269aa0014989117930109310029a48060c710008c7520e408618e060014a020080500d404a1a04000153010c206880045114411e7b9222c40841010508011800c8d0022b011401020a214494e00218485438708b88050210c208680230302ca0c243a43581000008349b068400c80208802601210010a022550064009c828600009695648b201401222c05214a402202028008b81090100144210842c822620005092411690c440000600418300190044a48144004004814a20be40016800268307e90c0120521221000830154004091099001401072b20110096a42b60089cb92000224480522612588062d00bc282488180d000006f2b0400802d696d40a09281182440c974001a68048e4c1030004963014250a1000652208000213096800ac0860a67a106102318802a00480c400080080312592a0082780302c8f102089a060084e484311a004e3a1572028414188601940024003b8043330643002c4800e6e010128086008a402026463040b0000781100410893848020a000053400381b828c01484030291f0099085800c4858228a060010080200a92100c7340408c614444502188417050c0a0148000940812d8829aac109cc9a75e89ae2121f33e1211d645eb96),
      (127,45,4,2,0x172a099c419697f17016967dc66fab17,0x6010c40300104cc18642229802423930b40a0902521220a50002090212f0d283114080200309981002845080501b40b8c51000460061800611862b842c82640960080000080c986280356000d44888c50103300848802400088500e3c9402395881884008300220b0902c8340091814a5091a10a0222b01c022834034a080020180668f26e000001da38002110950243340002c88a00000028c8087061603d302f00a700804050101a252644422020110021200d85002a42b860c8000612b10800260c4972040c036ca0210440720133c06081426830028840052080a404900480050c84e0498800e250548c251410ec1102432146890046882604244500588001142108710270a12199518090080400a9e202b41440570494d4208880040a4040c000400d0838992cca8510990410050730282000245ac04a448a0002b0020c510102246879840320e080368211058004f70208c61f0808480212001302a94108902000180a041040cb81e60122090322a00e012c200051401b0082263a0008100d003026745a004d339000292900428a282614025090491d040a9201220bc11060054112002010218022719003252558001408c201300436480508200441b1039100102805458009a1a480612000106a02089108d86038560890c901030b0021b07244d94240440302009c81005c5a2121020e100d0609181cc040800328010008308220b9013d002431c61bc062008201a1b08c81a0403581002030c1a83c018104220a08c0002d298340089a800864c97c8c020465302110100406a1a360d031020200b051030348423002e430a0922878222008908020f1800240802807721450044084d4300038091809a2281108370d08246204000002266e25214414b02d405100402285001053a0a00c005293012a012004069a34421000260294510442039503916808300011ab80314020083055170086004050968508890184818024432889008030a08a40264449108108406922a400aa0a01408912001053040656408c3c00993142040604004108858c0444a280542003065a8082a070a0aaa04050000c3340ce07020fcc08a20040092882d3a0800500063200002006082b30920092a028856112330cc120801824c0ec8448043621920000030a900c68013c0428028410050629430404024550810300b40002131a81a1b0880288202205200d87428000214f010200058691041913ca082001188060528d0c049028062d0a081280434020020e2000189809e5010025e301a208210008005a08009194519cc003200c008280b4212ca00a0003a01cce002420c0692185816413480649a0404889940103015028a18807084508080403c502150430b8290a1812412c6501a088004000a801a140810028915a116484a104a928040855008412a01808030d5800114402c0c586420022a5844082a9800002480780e808a280905321a408870420100110860514216d7000b6040800428ca001c401470470d0800034501474303008c4432a8002052250216c4005500229c221a0128c008028c2a0d00a4042032289008ce236280042414c4a0882c01610d0c115d040300800226a6b80a2088808304528345012001466814c859402d1028d21080601e0284023000b8d001904004024891a1702020454302580640043042ec0b5400538040010404854901948394004100d400c180060082cc80295150403b0112081304c50a100110a111014cad88a1006816002494e060448010100400517025a48e608053280669049061120008031181cd484110c0112122118c50004d1188108615000088406208003c6c282e404174400c6000058000a31a6438d080304c05180011818624000206d281715804042a0888416a084cb3011210290100400a10010110a60a4101404d22e8260558289c4cfc000250b10000c0008c0258a310041274909c6841400020144040039441382606061800160104281620024321ca1a45042918043040000030338001b1a20861632181041232240230040980020320880a8142098c0c0056d681020004841212c02a8010031a582908816111c63210640ca000e0c104492b100080011081c22122000188902404013c05a08b2d8814c2904000900004d1203204142344880400444281782cc006c6e440a9000869c830115a0ad500080c08810102864205778d2a240640400089000004b06cc60503a020004a3180810130520821446000020822600023420488e458582438420c003000bab0114ac10505468c0422d205858210408428a0340a4925000542400281481999c0109c0022001a80a240802250046610800d01448800b07708c00034c0009794091045082462c208f0005229800100006109391a26001a205acc0188100011603212c8509200114054528e04a8806604004000604883b8400d410b032009c0200912880224a450005a826002002114014c1a120100b4109869a900ce0088a00642611703c0080440a407100d2201049028c4002140453006848103f00e00068120810111624ce88840608aa028140e34200615611800100201202608009164b201a01d852c0a2032828001146824000284101611231016380c50a1086853000e444060050008b03b82c2b04504608024428000a25c600a02070c06120014ba88470808404562a001148213430a18d104080169041cc80108309840c01000b10b042340aa20c0114484403e848801700c8901902c022e0092820030c143d2001122101448600216641206401400904100126701411a20180000000000000000000000000000000),
      (131,101,4,2,0x22a273a784a132c03fcb37ade1a31babb,0x90022c509100423a6050004184a00087100f8024839842890881010db88282000821102048401c98e264041020a81013400d40b002860400010081011a0418ba2c4288a81000c420888018a0821200d61e0010b04867c9380802188142200809201ac04301d330400120288811010512c400a2500ac8008b171180020c08014c14c1460092a1019831a400c42406060247000088320240a200418f692a9406210200124844292129504416400002d4c2005822004206c3040010209c8008258a2028d801027082290100900812114b32c810040110c190540e1a4000030170508106620584800e200702308300091412900596240148002198503200860323120402066041a0633f022008541018406004240a440d4446903000309080044280d4a149240ea30aa06108101551421c28446c03210200150201098441826169230048223a40080404000044081d4004073d11191090008c2a4070dab143100080240f600800402234a160094ec818202c81810870a41300401888865800c10b9824061009400073021a060020ac1102c242480328e2047000121514253219080844c1005240a70c50000e80091622100a2181334200052212000a58e02040b042033004200491181007120a0101254c146106022d8500804450ac04023200b90852482e14080430c50a8300c401830b184c09894006126044401a019021281238488020e58ba110c120a80022300f004282c22101848100a203045120a40404a2808008228f08e68240060001a0c1412a8096c00040a32200020009aa60cc008e002148b621890904c0100004421ec004480702a0004104100444818529bc0003000400c1fe800140448d8632a002250a8d908030040880c211800821504c08412c004152414084040188300ec8a1cb22b006849005104c10a0a2008910200c202c0001601012057842000a7cc812388f20016044826201808a04a3040a260002008090801020a301c056058688548101480500004a58488412102859820008c1d0a70014200840581820120848a0108ae15190a84920018282fb088000001c4200f21000010202c013217a04055800c8f008169001091020218490045808814cc0611042a248310a5110a860014402a226480886a0198092cb9100380080b4410210070041803510040d00e045004509605420c406821022214800840105b4244c039040214861108042b03000419208b122e2118804555d883c0a00b2808203400220000c0110aa0c37c41200041430324000211eb8a0882244e001d20206101020021475708d844d01041808001480c0204944160508425344041100600002d6042080349400602e002ca7110a052048c004003130001a0888a0945104080444410819281c800a5914001025712380c0002b100148400ce04004000a04000648449a0a90803ac3440048a24c22050040390015aa021011800920624214680448188001740083408884008004910025120c22b003166c3d085c0040008c84182542c1202449a8c0a304130a0134c1b1911002a4212041ac0031a4050ca014120703440b48250a001016000c64a12201089c514012824050548cd4402c10c9902603856c020041c042201a80714b00b0004c073602424002a4048200528980721302141190412201a2884c6a00264820c0d3442000080020549b401009616a00403001e420308240005c0710210341c0a08491860094c045080020b8e88500404c200908624051010c02282c7110411830724281f1019c080012218042941010042206812f08c143186211013112e20245a8000008148a410091c828508048304014402b03001c4e80c8280050820820880e800093968006304c6c440240a8e00d056c2b00140002259050240e04070c560064cc848084000600166094020604144200402d20061cd43b04802051a04408089f9084146212001c10009b150281822c08080103401101c4451e2bd002185180d00408a011d444075013010b21700288128080111520842030b0202022a83a3080642819901c524082aa920350020009065100d0400708b8180d04830000680881280450318a2400084100345c09914977204011091131082900068b025200cc440d02040209124a0f0d3800002d880a001038088a84030c21c2200883628104d8150009800540a3240a398810db04042a020702238013120c8002484201554b4052466883a482010101472b4102160520020808f006000a4b4009100705086028082c0400e011a220004c08c1400845e10358022001420c0b60e2015020886056202080804211004400415232c8083001246a614200a200081a4f0074009132012f201430ba3490023810242508501481108148c32024000304002100838c68688621704804ab8002700c24b800a002c0815850809c350400e2818800081881e21c508040103d0344824404200b48100810118803060010590810b201110c4382638c401010016856c08608020062110b8009e110c020d35c2500100800604c0a104220c9c824983a950001f1000800012628c03c820400800010452b420d050a010a44430c0202b00809b4da411b00240208286000002222072103d321468620000494468009104109c12040e48470a804069203209850102880410202883023416115202140908098004b08010444a20001a60984a8051637c8a0040825c1049550580c12214481a012a0042c210083d20b00800e20014d198a040ea40a62901408200900844c84a4400bc243118011202184224c380a0110112b028808a890a0520448a021442011940010a81020800cc011260a419c40092394a0562d2415200098841800600301024a08808281e6d00b08a490042304e480081081040448108d05c0acb2c020057400819c24428148465a430104000c10014e89126f40c01000098304a11214404022010e009974014585921c00001644040942061800000000000000000000000000000000),
      (137,20,4,2,0x1a74fc92abc21827733b90610f5524fcb97,0x5c166511918ec0984048101c51090180008045c20458504e848d0c0709514a010501179000022062001c00030930028d1400aa038802c045e81208c84d8264004951884031456104006400124040404115f40001600404552c02082800103202d81880000762548401a10848fc09221e122200814120561200978b0020b1c00040c759880e120181440820c909c4a5164784520cc41802060400148440c4508408488aa8d04000000cb0425048d8204c7225000849841910a09412600068204066ce114a021001001100a8a02480120a11868123c1002005284020062412644ba04820253004030049815d60018cb0151482a90200000079008e430a6d12059304900281acdf0b160002b00934054a0008839362aa1041380088e038407804d140008a4081883003c384810f40413044a450c053020a42565075c02508563020a21080094202266302c840814040440100428328418000401189112301042c30210059883201801244824b01c50a180843605618904c20a002822101720004090582606800803001a680200851001800400858514372062441309590908510ac22902c0000302041d1986621002004108932048500710004b035c00c210041098c500442308084028101a8000bb0784041971a00498a98a010441e0282680093242bb021c040180008140020602a18000c440643a091390620b2880820008a087d40082a3100040229094240840132221914004126280013082d9141cdd6211404520208780402b008000000872a864e2080108222b5043e509111ba0400c28c1d800001030100082187e0021618106c0490240210014112e8810085092814808235c09d02c1008c3880b250220904e2902380021aa3909012160098a1384030467064085645400218c408042044902b12821554886b000bb930009000909050581400916300682300844a0040e014463452080506000604218866040002802840200c05018e0e06103c20040a401094089001050a820902650824001843440a049068e10098e11e020d40c6813007200130320820a250440900014620410100c42c8a1120b010a600045610002800400b24a20b24081a10019040c40840242849c00141008a108809806cac2000a520808048280300550120fc0504a081027c0e50098e1020444504010429006404811bc81a1b04a0b163040848a44c0390010008210604883924000400a8180000408629012c9e9000438064d405082310081400204aa0108468002e40040200c004230509404e22004040123e29500110080428691213c0701811280054000a572040084085845ea510220061a70111090400221908071001b02106290400a02981041610489115142010a54022600a050003004004e183e6e2010410b2284212088c88036862420052403510010606350600fa99585a12816000100dc9086c8d0600087900488021801310940408282060201a190c8124c054920186a062628130414402a4254088804a869ad8b1200808841481883145240e130004c10e21108e82010a8ca47443010300fd222240a093b42003000008020020200d805100c020005d70058248040a2801801116c42242955ace01040404051d10284010a045c501010104039ad54a12211b44400c00a28100920d0075d000201804500d802020020080000600216e4828122225f80604061171298a84020b8844238419000643812514608c09410880802468dacb0a90088815212a011410640a32302b0c02495019240984c2c0203020a081014846400c20089004f080030589b0849d804000340a42d0d4caf803056303040045601250021230b6008988824210a2684104023b3e0c3900100600050280322015284021454448904341040ca0280104a304206c00470084c22001048444072c300220452bd10d08108010275280015000a440c0701e4244b0a10080440054a3e240101002239014850621001802010013a000b108402a90200140804620850159300e10004bc9a404a308100000c0a801000124e0890304208004004e01912890810634682906c2c09ec409013004a1040105111020438c805381f20408290501f82405500600a090080825280021a9b00c808842880414001c90a120108118104c0042c08126822926801000a00043510003284068244289a118040410231400048110522820826064002700640b18158203c438c80438b04902811610c00120853204820a8504004881484012810021e04303838c0501802010a00a000103308c210300030500825163114038100291080620b00634480140d050484800480064ee8006b08955420a46a0491021008118c200151350813073106010e428c8034240484e2ac2000e204a39048220526808e188041a05c81d62080940a485080408ba4414004201204901b040c342003f0c208004060400000dc18a180102ec444853e1056a2208400823930aa708000000806a0100f08202510144235d9c144da0864000a324100144c222640108121484a201000462a08015f082880020808a682304e4482e1301118000c2a0302001408000c0101c206ea1264800b20a03c1104028ca8c9002c74c1010f06e8000ac040a010808621100518c84100421801d60690004700509026488410020042330cc5c1020600001a04a21a84508484d4864112302761450d0801000c0045080200b2c00600800b0320d048100027404220a0028219048c350361080c2851c06920912400c02608cd0042061a1040624448c4010000c10a60a10040110101408109a06332202148008422820635085201d705352128206501851291064101784090e1e00608c08128800145900f010e0388800e41042aa364e088002950164806a00034687d9ac0a0049064d0245b286138804f000000204aa094540698c0035d40c90060100652020902e91324123002010a50020041e240b0c428240092028a804400400420294439b301020b0003241482844c10c90800522719020d8905210698000001058aa88908108511811094001030200c11982510f1345291c84982081140c0243808cd71810001c6820068f48024350241408022243c22481f890842c01095237000008c0da02604000a08201a55101003400017d44101010124001300104351460108c549001320d90988240bd101a008e02a801458a0064860001c002302200004f440504029454870185890b9050d1021d1008000c048451c0409010c81b8c4c453341d000000000000000000000000000000000000),
      (139,84,4,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x1000280241351c14508313c0442040980608094631c00445236404a8440880400a44280021a3804133440820d18121840e80022c0508008e4808402cde70000808423849002556138000900d0890822a08804ec420040889034106838280004604088a6e2d40800a021540980c702044040c33020000490e219400420c140d01086930c2118a0d912c20001114016918080051048a483420811a01681288401880890301640017600222b828910824140902a40110d30192803404048830c440046a60a85488091058043110e42200c10058544030602a11021223080c144024782018528001d0083037014004822006c0b040708002220400028a10138a1b2c0a614b2840456100a23008020020069088119c09a8d2002205012004a12080071b2124d304015830601c6002040102e80001214f0e425880436006400005008d202200218d07b82005a2a12f01071404a9081510840280080060847460260c100032501128e005b9013220080a006218890a00401008e65014a0c1ac0017004101402495ca00003082044a20130522f220ba8342008095210400050400653c540881034034542082001000e90d28c83888048904170044405010e06201b891180008813a0680d7c212000038085c04a80c04111001a01cca0125438540222814291002200a130001003814804e08250158294129089430442500d00101914841ad0149404907010802225500ef7300808840401240012480001cc4208e480205202a5000e4110c84810904c84002100c45218024803205501a62882d084a780220170c00066104438000023274288209201420500f53804020211018809582c8450007048361240000044b4b303c01000f1008004a1272c1810c902a0684884809240200ac5c02a51064841080200a022e2000598308a169020a083a63400442102041010648b030a238404560ec002003180a9408240004890222029404284000101aee6270024810204822082500b2a50092828b0004c4881310223072010a04d0200844026a81c10621205c034024052900082214c96a008a1052101d0807e4081005041604203809005203a2018012817621241248a480028111c15402004184102326102e07171008c41000087088424c082801a04190145023d0084218145410818a91008230004209055f8000c03150a0a44810a0c90004c049000410015c990c690240822012449908010488a31c28235180888701140085e183040b2228044031804048860091e102046a10088cb58014242408102b002409088005e8782802401000a215e01293044c1c6028310400428c0c8049820c0041522023810010f82600008e088c01132302010864810003b0c4a0acac8e001240410186500a01000f20c4974105812401a2400000014560851901220988540e06c01400944060166400060600a0f604f0a4144a0001051c25a45600420460048012459024604014084c825051000200000d858d9b01b00150201a0b2041050090b984c400895101c44008a9022301459420432024a004321200708050c140308258014c350c182449a00088c003424800522281a10f025880114800448a010202a800010610053e8043829d22882031020022445802d484400d0382422481403640210828d41b374800190a040312008410c00c9cd308c0c07100244c14000010800c6110900d0d8022a083c095100004040a807524200318002002433d002150c08cc6c00036482049062880580c91a18b4002322400828261080da2448304a82201015084400c051820083924460806110824082843074060ac053a28000020059001cc0a06e0600020e46520292a4040004008349715454020931104205198030cc83083d2830110281010020061c4d00108431012f00218200033482211062041001c1191c2a00801248403110a2b0b00312402c0274908024992007608801a2201821a10c64100000040840426c64b0900750406820199005481910412020cc1635008860136442088308118484435440841282080ca00540202020024102c015d9960006f20288048230a0e4a000902152300440a4610c58a874018081100010b0302081f9a01009084c4026530625800011040580616230084481820000c084a840939099628031ca810000e025783288001a8528400014e4800825008180433306a8260a0040134026454400424c0090e08ab04808203412040242632052082a880822443d3104184882130009009028241300061c05a62306002b008610011e08042a2100001288a046810c862500625a0a842300282103332905a4a0a11c10028102004981008110494828200120bca250400ad0881326804000024325e112a88820012a44133b0204810e44100091015089000354c12082001802664952140a004405107042905608c808e314040801b8aa002280b058000059010040029c242d10a588287100090a18122806544081a208120ac02a82701d2000500090400010808452555280400ca8162216c82804a2610046102822c308211828e06a0003401005230c6a012300a034061910060230482280c8a08402a1e06044808120db1010800c35450020002510705159980001660a000300cc2cc2200a089002c868e00880ac2002c0840244b00302402109193ca18100692a01534029c0068a01150808008641100720c2c002199c051083c3c004200638010811004801ab024c4002522142801091380d1819150000104014c10d294f0481228120428001210680040c19120ec420706c521000a220040604d208a860400f3500082490f0410203439429018082104640032c00118830e2144036640ec09290940a810041841800200090712081c801ac8c080c05000a3a24044500ba30840480e11c16008000048a580e8030018b300008a42005810c532800930981a58aa00600a0120a1a00e4001292809c00614104500c03882134a2910894a060180280a10210101c1040040801192331923510618230a0181a806083501400050c00393902c3850105c28c00002005000545022462a1c95018800000844227c80eda098091c003040201c4c02d000315281c0920c6a04201042084810604011c02038e82000085c108d9192052330801e002090920629b100210802c225d1414608210ac080610d404800004013a80c60a400289040616242800831c40700640428c08101141cb801200a5486500e02281059ea0a00821450161404003c0b11004200098534249901012000095814252118c8203041bb5020066602100038a008a00109310811a1100b58113410812420006e820280198300501c0a8004a100a0200a08b1a834b030ab7730c190a4be0af82daf67cf3112af2),
      (149,59,3,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x1614102910101810200c482121060b1006b0020008b1082084060106a40495291c00d202d9881848002be0000341424404289500e01d0e585424f201060489000412a120625804001500281106a801001006c20290331310020240928b0664041a0009e94204208850094420000c003c49101d0a400c0f21512e20000621010100220100180000a2124120d854102523827002b9583618c0042210c0000dc0d102040024401222d2008c0740820111c0a08a889e530801949000aa042316e208102100293570000c206051800bc81022344000041262030980a32012d2f0444fee86002028c311b0040201010882ecc08c001842061a00021640581150629a40a42a018510c11005215dc94410488289c2001401080425340507018048140944c6025300010014912024da9010004485a7000a058424811088200203a01002860a42e54308328e220119419a0080004805412c16c8110c8ca08880080c01208b040020100400a512011440f84bd020380020260808a1000c402001029946e10172066ad211004210131244060c0a0846090810820080a1ac148118114c42021c214e00506401510300c500c8a4054805c88c181080a6000904505080322a0102002c9010810088812622488200980ad4018c088882d05004088400054808111988250b89043a05060d0483081069408014e840740049084511400f8004000a88844c0400b1c0e1048018412c50300008022428828d02ec12624000048004200052400cd820210a641003203989604424400825031b181c4611802400100208f00048341a3200801804c02120b23803020bb18840680608281540c4485018001505601a40423002000a078008dd801181c4e004081601808494bc400c810150001610188310b0849b842000c0a407d0120cd0004403002000300428a2ca80604628055951080a0820041030001662941004251800189520414030c80708841082082b4496c514100001b01700540020c70c0684949040000901010261824780319b8454140918006128201c1b804065d204241810008801613b20841504c7b9430148c000440120100120658500404441100023ac090874400292102010e132c83250491230149112420846208404404550286b22105420061017a302084128210241840704022180062b828162a68c000008242419084004420020024a81a1b2040a0004812200d004c3552003502023061120a26201c10a459e010e0022206a108220005801087129620602408041026c10894330482c8801b4800220c0262102e12828004810158012805a4c4002ac01d851030872ec6669e6406a8014c020883a800140010080420da409081516120e000285225018900002880040849280222041222101046c1a0944b080224020040401041812824602294110144d2a79e452101c2020f1880185423105c2da0002018124c2020106003e8c15809030281422cc81100d30001023999500085012408975a600c10a044c819a101a9008862a828309c89108800c00304489810e0184b110800106840060820e143e462950000a8030e0100962120e3900124288040480829d060424082442b38c208c02200180698141068b0990a02902100280797000c00022080800030694b003144e00a08004c0289200ae0948c600c4b00891480c640420801204212347aa10a8f24282270308201020005142402cc20870041c003400c0650822c3281080b24210401c7140c0bc0801889401200000102a3c2005009a894540028000c2b0028404445248048001c0990642484010207480040764d5001b81280189260401048245160240696014546804744106291fa8218081804068801448110058d00e083101181c4088310940ba02009210d002402840e2522024c1122a8a0005020c4220c46c08030860081b1182211820500028aa244192022523c10a012005842480202e81484608811c0c40440838058d00440914008b0100c080c20afc4a304117100b1514034b01203451209040103248c00a40ec005593701000970204010921304c85c000900925111010a006a18000a0015148ac8050021e2a04000002401488c0081e8181471c0104212680840a61a20853018016001c100700219a0121450002040208607220a1278a842af162421024008210131809448806918031894a3a80248a01900082803914600694b06000080822000180074f00a004204a0284c868b041404b00c00220188218e6a112081210305ca080941008a124004e3824234804038600a800054a113e143820830010b04000844690c03840c89106001800884489c860a0aa308804ac042cc0991028418032d748812405080054cce204000658044099a2140a060480d418be00304020219240c020002da1d0462150c008c782021c042513cf2a591404414a203120a40c104010100201a2008691482c1b1040422241022200a490810008a000048c052250a00038243454084812d801008040014000ae0882019400ab0133cb331ba70860450dc01aa001192d00a400d40409000a0a43a042320182200096c0089a09066148845b204100812030234a4708400d000220842b00220038403cd12841c023228244306202056012556190058022409000281026c2c0a9200200211001084c121208000018b2a340a0ea3000c220107010c120420a41082062f40430021504026b0a055101101082310821244494062449052609a64384020424a0011708481ae200044119010050d302400402401100018940614ef1901410826e43400880040c121025d30100ec1c020a43000c48141510ecc600f120c3204040481001049490b01871820015007406c00004145134916a0820841088700986014102548c000c56100414a3340006041002082808454d500a310300a9a28a100600020060110005982405f01281800210ec908684608c043400054040980116949080c03408100391c0c400dd8800f02800600621012c035054000c05091181540a0830090108c6e820600e26824201900c0080262c16190007882004001200c4311c0c6c6052080112110348ce026004132842020d9801250002100090000123241ba058a08a1220080006051a410c00904381c68010191088a8001000f801445008490017010b9400814b040860905830502e1848e85208cc44080950001088100505a0888818c015a80c80208922324088804084049a0020402a260085051048003280840c1889d00950028980518060454013050039421c202119440cc0941ac280802084084831082818301124640021004425ab30274043b14ca0400201180042a8083202000e0205e90f8114402452801004020010688240180800888298984409b41a4150010000802cc14c402238a6086153a12830a00442e020020884409210d0280072d091000404ad920244940040006520319148140900c070500652100840140021c8a089041149dd425004418450c02a12812ca305440d013420002c30210c0018819ba0884040201006c4618a020030bbf91107a5a4026280c860232410000116220409e800c50302180007564a0042040823b462102a800494c008653c88a88281c440208170188065a22401120010204581d80001842210018c340d4ea00720e25204150d8241242280000c005022004040423000023a4542781801285c04491e00180002114805088210214bc8002c10133068a481202004646604a021b00400400ab0440a005400100d230242a41000489030402792140d385c0380548a10112141600003ea00090c08cda025801c4a549012b040301082084688006006b00468304242091802040c04044a0414353d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-105999) 43160 1036 24864 256 classes (23,8) 518 518 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114449Form65

namespace FusedCofactor114449Form220
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617774293 (-17649) 113080 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 617774293 1036 24864 (-17649) 113080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-17649) 113080 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,5,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,5,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,5,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba),
      (61,14,5,3,0x1713e6940a59f23b,0x8050000502020187411901049040800202000200c3004080107000000106800a02081000101e0604914200188100500508b0111d80d0028c5485201000090002c01000810e0024042f9040200a800b149084310009220000400112102104200800081440002240000028821000040420a004008000428880022061892f0040240464a0068c8810044000820008050050484000120800004a86004445d168000014008800404080e0a320298021220046e1082084408288180502000000050789828c0128400400001068180000430112a286241800c08404a810590c08842481800104ba2e904000c0921088184d040a901081800c1230a2a4406000000c0b04000018010a4018a0c8f01000000020500c0aa08110820843b100224200ca0262830081010008801404000b45d11100308900000824000109050050080020800910040898b00293101201007a48c300200088a100008010028210100004208a00000122000114080008021042042440010000224801461084946800a8020104fa1012003800800401a00048020402509518a00580dc440688500500408c00214490303804000408202800b0400000070400810061802000202008810490404c41708020205000050083713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-17649) 113080 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114449Form220

namespace FusedCofactor114449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617774293) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114449^2) : False := by
  apply PowerfulCofactorCharts.exclude 114449 617774293 339 [(-105999,43160),(-17649,113080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114449Form65.verified
  · exact FusedCofactor114449Form220.verified
end FusedCofactor114449

namespace FusedCofactor114473Form83
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617687943 (-100695) 54448 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 617687943 1036 24864 (-100695) 54448 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-100695) 54448 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-100695) 54448 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114473Form83

namespace FusedCofactor114473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617687943) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114473^2) : False := by
  apply PowerfulCofactorCharts.exclude 114473 617687943 339 [(-100695,54448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114473Form83.verified
end FusedCofactor114473

namespace FusedCofactor114529Form48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617486577 (-109921) 32160 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 617486577 1036 24864 (-109921) 32160 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-109921) 32160 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x88605a00c8e8),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-109921) 32160 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114529Form48

namespace FusedCofactor114529Form200
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617486577 (-34529) 109200 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 617486577 1036 24864 (-34529) 109200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-34529) 109200 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,5,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x124409600280404e6080230520207c182c05004001439102900d0c830022d010200444080ecc04e800232c9400180a00f20106813041508622ba00021a0041826248042c40462109544820240271144060e003520808323102408420c5a0e242129034c6890080242410800210b20b0805400400b81c741c1080210808a422d008045424ca0083508090b500107101c0006221220040133688420841100123961020488868209166242088b58206400504408848100952019424180103016188a02a011b88004034c08621300000ca8800c2980304816043c6540508801581411c00124c186c390c0005840441c02481a8408b208766012208090300420691968008140210240954100ebd04a0012422061c003982441601440d212223094600020258130ca140d001082084f0840e11282a510010b80040119a898094a0500260c018eb214008a442005082d48201081311048800224d698281c00826800204d10528a8040810203167480106828e806011c00012c40838184164860010ac440a9122014400705010a0182f10a2803ea4008040872405a81c10c900288825106001098415888284ae019002000000000000000),
      (61,14,5,3,0x1713e6940a59f23b,0x8c00004820818304c01680320111000a002c4c00034000042214400238009089000686100008444244016011048210044018812908996894e000000100802ac58000000820041208ccc100880014289042a0023220a48c000800880010102c80308018081302180a001405000290601090802280000848100e10032d04a40080c000c4044042198840041484501202040040011400050ac088c021806400c40840d0000140984017680259800004000169104820420104301088280008908380482d808006000282400008a082631e0038400201021000109b810819000044004c0c81c88089c09819001100004c0840ec840004204020010e003c63208288000120a000300080da0900e08488000a0884061040210209044b4000100000cd200b74010c81400005810811801300c2018881a8500014400100102024051094100108cc210110118001808012905a6004380409080000a20084840304a000501400280c2064080c0086009a04040008800800189282262002a1048a1400088041998824100208000000d1aa008040000003948b4c884a408c011004209044034011211108000430b0004884800e200114221000016000191a00280044402600b4019060c082090000188000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-34529) 109200 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114529Form200

namespace FusedCofactor114529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617486577) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114529^2) : False := by
  apply PowerfulCofactorCharts.exclude 114529 617486577 339 [(-109921,32160),(-34529,109200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114529Form48.verified
  · exact FusedCofactor114529Form200.verified
end FusedCofactor114529

namespace FusedCofactor114553Form208
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617400328 (-28025) 111072 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 617400328 1036 24864 (-28025) 111072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-28025) 111072 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18144890a3016),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x80002002941c4002208804aa2844100004903020000c263803904068c5840440101821900200804a83000528060a0228008a100c05400a256908b046e4c2802a209000b01200a42260643415a10008262002ba800b00196a000a0033044210588048800604c000284048585407384c099a2080642681108218000a4230145632521293105c42c08041820000676000080a402618068c1488b01083940008160b0200004221c9874aa800054440a08a677830274010580282804c0802201620ce34a009203140400990218454e88402305800082098020416004a93e0193800645002c4384c414b4c060a608480e9412e80a1010040260c01862ac0a4a88e0782099200978ce1208209ac49072900000000000000),
      (53,21,5,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-28025) 111072 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114553Form208

namespace FusedCofactor114553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617400328) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114553^2) : False := by
  apply PowerfulCofactorCharts.exclude 114553 617400328 339 [(-28025,111072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114553Form208.verified
end FusedCofactor114553

namespace FusedCofactor114577Form41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617314109 (-111215) 27552 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 617314109 1036 24864 (-111215) 27552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-111215) 27552 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,6,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1c88092039008b0980402441014030b023350210801d800a01f0040184b51044430380a019000010a05a9113141804b0400512c3301802909ba24001220c4900250274409044980910044e3290b860205008510017a3092135060810500440863121c00406182110c4c64000504030c48a8092045036014e101382804802c19a084070039834126400c80c080642188a200c93000000d440025e001491140a0820a13461205202280240c68400244002aa50a4001482862e00111c160b00114a8504811288128110a60045258070c0146040000c42a5c910420ac041d0805348211035883a3ee52),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-111215) 27552 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114577Form41

namespace FusedCofactor114577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617314109) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114577^2) : False := by
  apply PowerfulCofactorCharts.exclude 114577 617314109 339 [(-111215,27552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114577Form41.verified
end FusedCofactor114577

namespace FusedCofactor114593Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617256646 (-112545) 21568 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 617256646 1036 24864 (-112545) 21568 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-112545) 21568 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,5,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,5,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
      (53,21,5,3,0x12dd703303aed3,0x62c89803809481115214280ca40088a0be004089223908800804a500311281d082408410a2852a0011202010b850a524805090a100019128d42081114440309101388640600440272140480509129004f000a08308ec0021059404c00c30b851000180180049006984c00ac050242094850d1055000da1080831a12061b0801402724307840830928050128ca8000369881ea0c0221a048020700803438a2282418121004028908900179cf40048848a01404240c120a228e16008070200802c220182bc08cb60000a98a40500a4860810f0612720140086c30242c6080842d8005504585094c2120501a80190cb0049000c00c000450e8618011014d042001b8c6082800790048448500901427301100301308e4044860111444082158a44c000408485009252851e84020244002a50a28410812081c0a4460052902800884e224880003e82888012980a1425444094c0e00c89a300012dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x128101f45024480e600240416020a0393ca300a1800091425038888c09629c092408180c4ae804a02008282c00308000ca8b82b53081586420000808da01009344288ca400d32002044004210620184010c095940188553102542028c0a0200138806d84080000042212d011028399080521068ab441a4121260e10e80c4a2840020d030801690508004d429343a01934c2020328248912238651054051902b300314c00080380462c4090902422008504002d0418ac1201af040801073ba0248a102433888848b0040435202616ce0a1bc41884060362a0c854010000210051450000485448190c803008800340440084019900420611000a2822500203927330481410603d417010622c070010240b00240028360c000144143160008104400012980b008c00880818802473c24e9b002200001482050851100040942800014e8010e2016288800ac81c8848fa01028159009804288449800844082e1003414158e8892438400b504c484806c046008040f608112c09181001058580009a04081404415e10dc4020a40c280160810089048000a70419908c188000080915582030804634c88020a0032202000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-112545) 21568 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114593Form32

namespace FusedCofactor114593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617256646) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114593^2) : False := by
  apply PowerfulCofactorCharts.exclude 114593 617256646 339 [(-112545,21568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114593Form32.verified
end FusedCofactor114593

namespace FusedCofactor114601Form124
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617227919 (-83849) 78120 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,15), (8,31), (8,39), (9,4), (9,40), (12,7), (12,31), (17,4), (17,24), (17,36), (17,40), (24,7), (24,31), (33,4), (33,40), (41,4), (41,24), (41,36), (41,40), (44,7), (44,15), (44,31), (44,39)]
  refine @PowerfulCofactorCharts.empty_grid 617227919 1036 24864 (-83849) 78120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-83849) 78120 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,5,3,0x12dd703303aed3,0xa049ec7000da00004580100016840016120000a5972caa8288400000840c04012969be0343010482806289e2c0ca08000908a022024622b004a64f03d2258c2518084081220e8358f10010480a8200289061c91d10a20010500142880c75808133111510cc20d0d4c09450063fa0c380221001a4420000800a0011a10015800028030200a0000804a410250100300242012b00022020004a68c41520468c4d00e42482b454c0104062000890848800230104059516a09213805918b10254118a2900020220006a402120060040520412900800028020600a0000d40042c400280080002112c0042600e182fe3005148195858219845444664080d71008a14005040062845c49c304880020a8090400578d60b8224081080c5218d225e079329006a231002202884800092981a3c8a300a0904061603ecb0a4010181080020108a0aa9a74c2800024340010b4000400d100042d80071bc90292dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-83849) 78120 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114601Form124

namespace FusedCofactor114601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617227919) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114601^2) : False := by
  apply PowerfulCofactorCharts.exclude 114601 617227919 339 [(-83849,78120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114601Form124.verified
end FusedCofactor114601

namespace FusedCofactor114617Form149
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617170477 (-70215) 90592 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 617170477 1036 24864 (-70215) 90592 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-70215) 90592 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,5,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-70215) 90592 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114617Form149

namespace FusedCofactor114617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617170477) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114617^2) : False := by
  apply PowerfulCofactorCharts.exclude 114617 617170477 339 [(-70215,90592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114617Form149.verified
end FusedCofactor114617

namespace FusedCofactor114641Form80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617084338 (-101841) 52640 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 617084338 1036 24864 (-101841) 52640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-101841) 52640 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,6,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x2028080cd60c0a8181301628408284244a29202244008e2c0122088c108624120082f081e00e6918000420142a1882220b2a001010d5020085600e3180434128063a20160803c82204120800c0482417483801e108400040c54a70030600189c8010882503688802090c834e80004a2312001080b6d022806441640005c0215a05084c4811808825008500f00d03045054224808898441544aa4008301025860600c21021c0e01b1009b010094485c24001540883102404306484c10480a581200c6081204c851000ed9100420046c2014a829051221200a26c280408211c51440235883a3ee52),
      (47,1,5,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-101841) 52640 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114641Form80

namespace FusedCofactor114641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617084338) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114641^2) : False := by
  apply PowerfulCofactorCharts.exclude 114641 617084338 339 [(-101841,52640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114641Form80.verified
end FusedCofactor114641

namespace FusedCofactor114649Form157
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 617055631 (-65351) 94200 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 617055631 1036 24864 (-65351) 94200 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-65351) 94200 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,6,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,5,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,5,3,0x4351b2753df,0x4d624839480012f19c2410444703c104c908030c55814945080802013050901d2825d020a5a6030530c8a005887098549f00c9c00013004082c00a01182c000413204308a9d10049018a02004402c419c694014140260401f0604e8020b02a22050453383930e9550003058100002110210728001030c03460a445ac0001014804c020c1000033252620b885801180a2b1929022104300014ccd1040321340b0a80e7098102600014202420b100910008005001982217500160032d5080041310014844c0c8682b04800580900508dc98500544a00512b484585001142018080029403050120040100950620220080c10f0072080d18b01810000613145088200009220011044025500004005283800000000000),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,5,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-65351) 94200 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114649Form157

namespace FusedCofactor114649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 617055631) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114649^2) : False := by
  apply PowerfulCofactorCharts.exclude 114649 617055631 339 [(-65351,94200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114649Form157.verified
end FusedCofactor114649

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table114433 : choices 14304 32 [114449,114473,114529,114553,114577,114593,114601,114617,114641,114649] #[11,3,0,7,3,0,239,3,61,5,3,11,0,3,5,0,3,7,0,3,0,0,3,0,5,3,0,0,3,5,13,3] := by unfold choices; decide +kernel
theorem exclude114433to114689 {b k x y : ℕ} (lo : 114433≤k) (hi : k<114689) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table114433 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor114449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617774294^3*114449^2).trans z)) limit
  · apply FusedCofactor114473.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114473^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617687944^3*114473^2).trans z)) limit
  · apply FusedCofactor114529.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114529^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617486578^3*114529^2).trans z)) limit
  · apply FusedCofactor114553.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114553^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617400329^3*114553^2).trans z)) limit
  · apply FusedCofactor114577.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114577^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617314110^3*114577^2).trans z)) limit
  · apply FusedCofactor114593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617256647^3*114593^2).trans z)) limit
  · apply FusedCofactor114601.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114601^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617227920^3*114601^2).trans z)) limit
  · apply FusedCofactor114617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617170478^3*114617^2).trans z)) limit
  · apply FusedCofactor114641.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114641^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617084339^3*114641^2).trans z)) limit
  · apply FusedCofactor114649.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114649^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤617055632^3*114649^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor114689Form217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616912150 (-20511) 112840 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,9), (4,25), (4,33), (7,12), (7,24), (7,28), (7,40), (15,28), (15,40), (24,1), (24,25), (31,12), (31,24), (31,28), (31,40), (36,1), (36,25), (39,28), (39,40), (40,1), (40,9), (40,25), (40,33)]
  refine @PowerfulCofactorCharts.empty_grid 616912150 1036 24864 (-20511) 112840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-20511) 112840 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x1118211504496),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,5,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,5,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,5,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-20511) 112840 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114689Form217

namespace FusedCofactor114689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616912150) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114689^2) : False := by
  apply PowerfulCofactorCharts.exclude 114689 616912150 339 [(-20511,112840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114689Form217.verified
end FusedCofactor114689

namespace FusedCofactor114713Form67
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616826101 (-105735) 44488 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 616826101 1036 24864 (-105735) 44488 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-105735) 44488 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-105735) 44488 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114713Form67

namespace FusedCofactor114713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616826101) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114713^2) : False := by
  apply PowerfulCofactorCharts.exclude 114713 616826101 339 [(-105735,44488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114713Form67.verified
end FusedCofactor114713

namespace FusedCofactor114721Form111
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616797424 (-90079) 71040 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 616797424 1036 24864 (-90079) 71040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-90079) 71040 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-90079) 71040 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114721Form111

namespace FusedCofactor114721Form239
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616797424 (-479) 114720 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 616797424 1036 24864 (-479) 114720 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-479) 114720 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,5,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0xc5d08d94410010004063004030008280c5b4401c3500101812010182d338889108800220104204022000146098f1c548376184c9480000666b872c020a9040001100b43a517059cae24025764c1507180992a034f5003b642209a92400000140a10444004200000420c81012d87a00a8881400c4080010058271d3ccd38068816954872602f020480202001260001000484021400120020020040c080884300008616194c085a0410000283005200108203000020c0020323947b01420bd46088d8001c80090004512a0ca4f00280b000201569950158424031730b68a00004881035883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-479) 114720 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114721Form239

namespace FusedCofactor114721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616797424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114721^2) : False := by
  apply PowerfulCofactorCharts.exclude 114721 616797424 339 [(-90079,71040),(-479,114720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114721Form111.verified
  · exact FusedCofactor114721Form239.verified
end FusedCofactor114721

namespace FusedCofactor114761Form235
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616654093 (-4311) 114680 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 616654093 1036 24864 (-4311) 114680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-4311) 114680 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,6,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,5,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,5,3,0x4351b2753df,0x122040c2d84829062ca018220b1488138088264100b40640308340e5046400c7a11060506010811dc040269c100b082a5803090818002f08c00d1c02e3052008961080805a15492091044016f10094a8a9002014c290103310800436c170000ac0cc69828464916000a06460c45050102800047d80e41c905d8000988204542520c0982840828d1409a24088c930a188160500490c00418b2840828c841787212220c11041d042a09300648001905286c09805068445038a68008a90448000a8acc428280a64f000a609a8408034ca10141063009a81880227081c901c80508a018084322b080ee8a0002ad2e084210804b8a150410033088570102419c8420c8210328404103c42580061422468fbcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-4311) 114680 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114761Form235

namespace FusedCofactor114761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616654093) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114761^2) : False := by
  apply PowerfulCofactorCharts.exclude 114761 616654093 339 [(-4311,114680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114761Form235.verified
end FusedCofactor114761

namespace FusedCofactor114769Form180
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616625436 (-49969) 103320 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 616625436 1036 24864 (-49969) 103320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-49969) 103320 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,6,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,5,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,5,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-49969) 103320 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114769Form180

namespace FusedCofactor114769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616625436) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114769^2) : False := by
  apply PowerfulCofactorCharts.exclude 114769 616625436 339 [(-49969,103320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114769Form180.verified
end FusedCofactor114769

namespace FusedCofactor114809Form85
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616482204 (-100359) 55760 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 616482204 1036 24864 (-100359) 55760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-100359) 55760 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x10042e1022a130b2003220488004a8700450408c4050c250d80404822201680401d0893411020380802820a281308180609005941930002124209015020011c05335e),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,5,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-100359) 55760 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114809Form85

namespace FusedCofactor114809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616482204) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114809^2) : False := by
  apply PowerfulCofactorCharts.exclude 114809 616482204 339 [(-100359,55760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114809Form85.verified
end FusedCofactor114809

namespace FusedCofactor114833Form232
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616396305 (-7185) 114608 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 616396305 1036 24864 (-7185) 114608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-7185) 114608 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,5,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,5,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-7185) 114608 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114833Form232

namespace FusedCofactor114833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616396305) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114833^2) : False := by
  apply PowerfulCofactorCharts.exclude 114833 616396305 339 [(-7185,114608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114833Form232.verified
end FusedCofactor114833

namespace FusedCofactor114841Form96
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616367679 (-96409) 62400 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 616367679 1036 24864 (-96409) 62400 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-96409) 62400 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,6,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,5,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,5,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,5,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,5,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-96409) 62400 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114841Form96

namespace FusedCofactor114841Form165
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616367679 (-60391) 97680 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 616367679 1036 24864 (-60391) 97680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-60391) 97680 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,6,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,6,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,5,3,0x4351b2753df,0x231d026000020e050151000080800d02524488d480110002dc6084100a28c00248820848d0805800081040c0d1104002210522a1000c51d01422453000201dd10c60700200241204821909c818e05100402044083412e2042980908058004c2030032080820626018010a2023082a26000d81303591402002619801105a8a880842c4402a08d025214001708008821100030c9a48030e82402882028c0c001405c00130104042834007d10922a4205180241d0a06482244148a04100d149d400400810528600250601ca12a0030a4004a014049a468800008800640622060f108c4909c0a0828002d9e0810b1c121840131a00a4a00000a228c429180321201164484d6862000a1426503038800604351b2753de)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-60391) 97680 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114841Form165

namespace FusedCofactor114841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616367679) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114841^2) : False := by
  apply PowerfulCofactorCharts.exclude 114841 616367679 339 [(-96409,62400),(-60391,97680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114841Form96.verified
  · exact FusedCofactor114841Form165.verified
end FusedCofactor114841

namespace FusedCofactor114889Form120
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616195990 (-86089) 76080 := by
  let classes : List (ℤ × ℤ) := [(1,32), (1,44), (4,23), (4,47), (16,23), (16,47), (25,32), (25,44)]
  refine @PowerfulCofactorCharts.empty_grid 616195990 1036 24864 (-86089) 76080 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-86089) 76080 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,6,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,6,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,5,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-86089) 76080 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114889Form120

namespace FusedCofactor114889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616195990) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114889^2) : False := by
  apply PowerfulCofactorCharts.exclude 114889 616195990 339 [(-86089,76080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114889Form120.verified
end FusedCofactor114889

namespace FusedCofactor114913Form152
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616110191 (-68705) 92112 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 616110191 1036 24864 (-68705) 92112 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-68705) 92112 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,7,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x41540220a8804d2414806059021562210a020af20001a018926002252286043104c8c0108705023232800b0af2),
      (23,12,6,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,6,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,6,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,5,3,0x35883a3ee53,0x102240000a2da19d1804843501532d5008001a02801e4a60a91440012002700036220c57a08501bc53898080060800018082100094018280001040b4206530d0c20001842202060400800800900050804240010000c9000808024081e80c9c2552d022c039667971c8340100020460050222a00bc3690102608400000840044410a05000000492b20884db8015e580a932031c15064dd48048ea7341d14b85a0110000412a08069c3accc00002526430dd825471e320c500008804084100880022112223996830100903010015870045b460282001804018c0400100104536217464a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-68705) 92112 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114913Form152

namespace FusedCofactor114913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616110191) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114913^2) : False := by
  apply PowerfulCofactorCharts.exclude 114913 616110191 339 [(-68705,92112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor114913Form152.verified
end FusedCofactor114913

namespace FusedCofactor114929Form52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616053008 (-109521) 34840 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 616053008 1036 24864 (-109521) 34840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-109521) 34840 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,6,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,6,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,6,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x3128014301a0244013034a0026380311280d140032503080a2a0240080653a220c34124004318006a0650280800928ae048c0882384508c5440810476800a800205810a5c008102904a50c0384620982040ba18200a0810007b2088824c9004128000451d8915048004350713014840310c1a14068008600bc0c108a04060046c80a888488248c420208a60c50220a0509c08530008329021140160cb48842000ad8080ca822006031008c4a080409c809e00524484a0b093c00044243060262410070680000ec694509002202381068205ae210016800a004690360088022c50a0ca77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,5,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-109521) 34840 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114929Form52

namespace FusedCofactor114929Form148
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616053008 (-71121) 90280 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 616053008 1036 24864 (-71121) 90280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-71121) 90280 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x16b3017804080),
      (11,3,7,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,6,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,6,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,5,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,5,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-71121) 90280 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114929Form148

namespace FusedCofactor114929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616053008) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114929^2) : False := by
  apply PowerfulCofactorCharts.exclude 114929 616053008 340 [(-109521,34840),(-71121,90280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114929Form52.verified
  · exact FusedCofactor114929Form148.verified
end FusedCofactor114929

namespace FusedCofactor114937Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616024421 (-114905) 2712 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 616024421 1036 24864 (-114905) 2712 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-114905) 2712 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x2608a42c2216),
      (11,3,7,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,6,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,6,4,0x121d47b7,0x821a0202400601438061138e1000880438080405c082b404061044542120008080a208300548002382958013728840595c208090081c32b18a00931004018419095062024020100224a88d20000598810702248de05cb045008221251c014c4020a8134132c00e4b002041a81833082925264501121d47b6),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,5,3,0x35883a3ee53,0x108e28a2010144d850081414828910904008d84029480076c88020c10240990a24052c090060860c909820aa0441881212890b848000d8804d8080184204381c180812c303002a8954801011240444c2201a0608a0a84128042807a1098902301002e010ad024500c882c810008405b681d0000944624401048641a021104a06d0183000c4e4000818a94e041c00f08420018090482e9e4110209040c74402c10018c021a0940a04010ac01c5950008086828543104447348c0002100105e103c004608431209011c580244125149011220c508105084860540c0980840501019ac35883a3ee52),
      (47,1,5,3,0x4351b2753df,0x8017081123504080831788c4e02102411c42908ae020681de042008401925c0084a90804177040401c0443004a645440e4849403815174081004a06109432c02810c337080204903007047420810091515a812552480005c08321a0d088904102c81943030885412e0128215c068900111811518224348400214d902962900433008023b08442c81205007051cc4102281096ac1080f8802101400227c8860c88188a261042161891920210411110cb81048024f200e0068852421659086800788412010a18806d2172060050a2805826a401180056a4600e0844a24219150021343480b028981a14203091440347083000710c838a08111231059810004491686c10050281514d10060080c076d7bcae4d8ac20)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-114905) 2712 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114937Form4

namespace FusedCofactor114937Form156
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 616024421 (-66265) 93912 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 616024421 1036 24864 (-66265) 93912 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-66265) 93912 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x441d00a31168),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,6,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,6,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,6,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,6,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,5,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,5,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-66265) 93912 1036 24864 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor114937Form156

namespace FusedCofactor114937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 616024421) (cop : x.Coprime y) (eq : x^4+y^4=b^3*114937^2) : False := by
  apply PowerfulCofactorCharts.exclude 114937 616024421 340 [(-114905,2712),(-66265,93912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor114937Form4.verified
  · exact FusedCofactor114937Form156.verified
end FusedCofactor114937

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table114689 : choices 14336 32 [114689,114713,114721,114761,114769,114809,114833,114841,114889,114913,114929,114937] #[0,11,3,0,0,3,7,5,3,0,0,3,5,7,3,0,19,3,0,0,3,331,5,3,13,0,3,5,0,3,0,0] := by unfold choices; decide +kernel
theorem exclude114689to114945 {b k x y : ℕ} (lo : 114689≤k) (hi : k<114945) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table114689 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor114689.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114689^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616912151^3*114689^2).trans z)) limit
  · apply FusedCofactor114713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616826102^3*114713^2).trans z)) limit
  · apply FusedCofactor114721.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114721^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616797425^3*114721^2).trans z)) limit
  · apply FusedCofactor114761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616654094^3*114761^2).trans z)) limit
  · apply FusedCofactor114769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616625437^3*114769^2).trans z)) limit
  · apply FusedCofactor114809.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114809^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616482205^3*114809^2).trans z)) limit
  · apply FusedCofactor114833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616396306^3*114833^2).trans z)) limit
  · apply FusedCofactor114841.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114841^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616367680^3*114841^2).trans z)) limit
  · apply FusedCofactor114889.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114889^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616195991^3*114889^2).trans z)) limit
  · apply FusedCofactor114913.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114913^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616110192^3*114913^2).trans z)) limit
  · apply FusedCofactor114929.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114929^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616053009^3*114929^2).trans z)) limit
  · apply FusedCofactor114937.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (114937^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤616024422^3*114937^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor115001Form160
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 615795848 (-63801) 95680 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 615795848 1034 24816 (-63801) 95680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-63801) 95680 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0x19482c),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,7,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0x61018c14a128cc80920192689c1420507080ae0aa4820b203c0440c950e411240a912a88a06a00660f3020461062c04a53ac000b4434083088d041a600d49205335e),
      (29,26,6,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,6,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,5,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,5,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,5,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,5,3,0x4351b2753df,0x500102892306312082038008c430065001160503a4004027c5298218300a58900500808400465010551c001108054600240064429c1750b106c142351a080975004c9140610032495293238008900080189cc5c9b424450081700008890b240048020e240a080c1220ab91a130028b20811f3900cd020464030c106405318bcc800a6cc1200d70001a50c10112841000a42c15869243b104400100020ac4f04041a020a874322407401f12195849c5100ac400b962b04021352080238c41b55140110412002a124b684240a903c800c6024022600138c1000ac54103642387380e5c0a0584a0c001297d85610e1988811806803814900e3230842e032432a839250155487164422102441478da81000000000000),
      (53,21,5,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,5,3,0x22b62183e7b92bb,0x64401050019101122ab04061008c68cc8460c4000040201120900014e0801052061400b04010280882bc21b880082c2c0004d0281ec1022581230224240360230040111248708016a0984170801a0a0ac700851089300108847d008140ac804ec5110015903910c0000a7400871000a10a22000812854d801100000a411010310048e784980094c05804600482862c001020881200141b060000a0580e0020481600208301ea0b80831a0040724e66090221030880051411068088010803320240c86401804400200a28a000090a9150642a0080001014378831080c06802021a90130b67142048671110917820400839dd012405a08315824035c848121100428208001007008c5880a028c81598018a50491224470ca20a1d00c9a61010192d20a10009a852651420010681840082424c1c21d01884029083455a20d84425a022050733c4036c204000000a840518140400204aca00c42a988108420c4030802185200699001022011b4020126885119840ac32100004006100019517056b402501004141601381248103018958a1281c444604b172794601430001330012020b01050250203e8a048901800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-63801) 95680 1034 24816 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor115001Form160

namespace FusedCofactor115001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 615795848) (cop : x.Coprime y) (eq : x^4+y^4=b^3*115001^2) : False := by
  apply PowerfulCofactorCharts.exclude 115001 615795848 340 [(-63801,95680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor115001Form160.verified
end FusedCofactor115001

namespace FusedCofactor115057Form204
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 615596020 (-31825) 110568 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 615596020 1034 24816 (-31825) 110568 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-31825) 110568 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x40bc039ad00),
      (11,3,7,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,7,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,6,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,6,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,6,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,6,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,6,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,5,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,5,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-31825) 110568 1034 24816 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor115057Form204

namespace FusedCofactor115057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 615596020) (cop : x.Coprime y) (eq : x^4+y^4=b^3*115057^2) : False := by
  apply PowerfulCofactorCharts.exclude 115057 615596020 340 [(-31825,110568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor115057Form204.verified
end FusedCofactor115057

namespace FusedCofactor115153Form87
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 615253835 (-100015) 57072 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 615253835 1034 24816 (-100015) 57072 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-100015) 57072 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,8,6,0x13,0xc08592),
      (7,6,8,6,0x17,0x18a122450368),
      (11,3,7,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,7,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,6,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,6,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,6,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,6,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,6,4,0x121d47b7,0xca121308250c68414b80010680e3112402541b001104580b0ea202a16c081221405330c9800a252600815800809a43003126a2247000c8620052c4421140e026405040c8390cf40480500506351420c8044112414a9402203314020a2b020b8801285820e0511801c4e8404100823504250401c80000000),
      (37,27,5,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,5,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,5,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-100015) 57072 1034 24816 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor115153Form87

namespace FusedCofactor115153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 615253835) (cop : x.Coprime y) (eq : x^4+y^4=b^3*115153^2) : False := by
  apply PowerfulCofactorCharts.exclude 115153 615253835 340 [(-100015,57072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor115153Form87.verified
end FusedCofactor115153

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table114945 : choices 14368 32 [115001,115057,115153] #[3,139,7,3,23,5,3,0,47,3,5,37,3,11,0,3,7,157,3,179,5,3,19,7,3,5,0,3,53,149,3,13] := by unfold choices; decide +kernel
theorem exclude114945to115201 {b k x y : ℕ} (lo : 114945≤k) (hi : k<115201) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table114945 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl
  · apply FusedCofactor115001.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (115001^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤615795849^3*115001^2).trans z)) limit
  · apply FusedCofactor115057.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (115057^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤615596021^3*115057^2).trans z)) limit
  · apply FusedCofactor115153.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (115153^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤615253836^3*115153^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt113409:k<113665
  · exact exclude113409to113665 (by omega) (by omega) pr co eq lim
  by_cases lt113665:k<113921
  · exact exclude113665to113921 (by omega) (by omega) pr co eq lim
  by_cases lt113921:k<114177
  · exact exclude113921to114177 (by omega) (by omega) pr co eq lim
  by_cases lt114177:k<114433
  · exact exclude114177to114433 (by omega) (by omega) pr co eq lim
  by_cases lt114433:k<114689
  · exact exclude114433to114689 (by omega) (by omega) pr co eq lim
  by_cases lt114689:k<114945
  · exact exclude114689to114945 (by omega) (by omega) pr co eq lim
  exact exclude114945to115201 (by omega) (by omega) pr co eq lim
