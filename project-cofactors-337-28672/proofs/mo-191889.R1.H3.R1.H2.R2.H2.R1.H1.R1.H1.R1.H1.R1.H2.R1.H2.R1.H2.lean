import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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


namespace FusedCofactor2593Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7715596189 (-2015) 1632 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 7715596189 3660 87840 (-2015) 1632 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2015) 1632 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,8,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x6b301014042032060540c24214102146089101251490448034710120918420c4007810f41001080006259c44411854282c2020015347006a10040a0520b08063001068045c60412081104f2e82412030008421e007040e52a3020004e4600183016c0a411080b04c24100448c4520001702db404200102682260144816a100e8010188123210bc0284029042a0a20c0b008864440491010025522a801818690203070384084300203640236000243a1229090230440aa08321260c20c0120694048a132048106080226dc002528043620041211228250502014364501008a28e2104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x20011402b38804022283a13288ac224800822012a2048680c0805c6204064860445024160848c80884060408210e65a82042042a80a85a02400811aae0004808081c18c0160800300814811ca934006030482002260930220214803a0a49050c98680403444806223004c0420c14c0024c401164008211c81a0310014c645420002890044036804001da016051ae520802080088250080e82122a28608802e41079008200fc02210808004208284061641524500214002a6013248208120828826810a310058414680058042860f121212c00005d9285002003850883804000100409cb018849a58100021808192030820a60103d0c00000ac21086448891250141000e42400210a8c40438a201004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x540e4408088010c9a6a9b900828040a00e1040100640208c8109010e0000010005611136043c0b07b8884822889221000144024c91e0b0811894964400a080320100124ae184f0114c4c6983570223010100408892300a408c0a88a041b35c3b0c921660486200400400422c3700008c22f0000018508c40120501c00048c003dbc49023010104a180418482484244220260000c610a1020100a0720820814d00003d4800209606b8a4407c4a815112c8410002b014260102c04101000052b354e04014040000a109200900018610002a38028818024001d084703bca51084b0496014f4298cb10212c1a8446a62c6ca0160428b0028607258e84060c8010280920501100182854005131402d0c5814380aaa56440a310707827464106b82082c08fc6502b800006400083810519d28983626620101c620d5a1241490de211008d1a1c08900424324040443800001918044885801c60095c0b8a004124a006c00180a282120200a222847605104b70221000e9424006080290a2538222c49430a54002044021100c4f20b4692244504cc50c50434a915e318020590c8301054809110800641ded400150925d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2015) 1632 3660 87840 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2593Form17

namespace FusedCofactor2593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7715596189) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2593^2) : False := by
  apply PowerfulCofactorCharts.exclude 2593 7715596189 51 [(-2015,1632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2593Form17.verified
end FusedCofactor2593

namespace FusedCofactor2609Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7684019324 (-1809) 1880 := by
  let classes : List (ℤ × ℤ) := [(8,15), (8,23), (8,39), (8,47), (9,8), (9,20), (12,23), (12,47), (17,8), (17,20), (17,24), (17,36), (24,23), (24,47), (33,8), (33,20), (41,8), (41,20), (41,24), (41,36), (44,15), (44,23), (44,39), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 7684019324 3654 87696 (-1809) 1880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1809) 1880 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,8,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0xc03a08e05a081020020560813422000849b86e4200023081110080896102a29a081000009e800120286210000ec8e613330e051194019220a59414c009c082000268031e03632b0644410930d02146434cd8050099494a28045ae00c0040e800201504080094000d02051086204261a7080309240a00100274a161628b4063c2103c740a0a80a5002200218020490a00888023220200408aa180040120a024000609a0d90c8c00c248002441008401606020700400882450054d061a4008ec4aa4409141000c08100ca356250a620108040db8251004c008e7400a94a08204e00104a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x921500056f704c00211120254101826134080318f512a584146146641444892c5a09e4601108044080054a1852468883948a128020c004852e0010881da41140dc42888a008090828a030006c00a490400a3a075200c70034224403130000038440404984840122070b16201108f61250490b5608c701008cc8d832297314103820004c00003a814c7e20682083ac104c5c83c1c118a044d4aaa0385034616805191400542830011014092028100260c042e349c0c2801a2840d00a6c68cac442b0690811a63285e500d241a42114a7b81c421700048030228038a80010c300012009210a00004050040e559a9400010104068100c8501a80010426911502a47c044a3ac0d2080025780001650208209c0a0100810a10c60000c8088448424824304030a410101881247b780062400070140900462143000001e88620001d86884004004008c240cd09261b8759b040a22a06204a0189222040101018881d5832c6465101e430ea490010098020a0044d25231021a0f1264804500010892228824223bc1a07840d9110d4001000000e1012102620804c0100410e00a040282013b2acb261002202044e054022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1809) 1880 3654 87696 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2609Form20

namespace FusedCofactor2609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7684019324) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2609^2) : False := by
  apply PowerfulCofactorCharts.exclude 2609 7684019324 52 [(-1809,1880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2609Form20.verified
end FusedCofactor2609

namespace FusedCofactor2617Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7668351634 (-2585) 408 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 7668351634 3650 87600 (-2585) 408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2585) 408 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x154034c00a5808c220104428306000820561218b0a202808100e0429305805c211050500002a88020092408950427c0c08a90d089a0a08590412e62810102880141831082aad08e5828b801600510fc848292585700882389c88d00800665c00002210001808c0009012044d80b0f982400830c002180099409a4c4810102948d74c0128113ae0f0180080100804208248480100282920998011001000410c40046251803e30441204904024102040a844000128000ea0508498079900764d4101a005801c004433511c041904242142400024109c38650b348801113800a50a40204a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x8064796200640a102104a71410a4128482b013111009811c2213019c02602012338608110282220015012658a1016a200124b4101820100652a380812408ba0e20488a80418074220360180484b0418004245c26a04544414918220003069303208c3c40024102c1181062681560202030340d08585047101068c00312d00dd80020025412510502c2202a02940014a4a0a000bec000d10b844106c40210424004682c1861025404c48c48091891901520430c1a0b100121042011b04110e8458001be80028292940014a02a0221a0504524152002000dd805a460018b040471050d08581606020203540b23040c41a04120011e18826064b06000220c4941115102b21d121000c10690900c0360221700c100a88902382e88124080e2a53004020c04169240022b40428d324054002220a0440830e6240203201cc064221c40c804446406a090a412841472904204281300234f13008000000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x1221e21390910062380425900806480d24085408c028400a0420ccf800e291c310183000040006808c029b04085b00800d156008c806154005805c06028019026189021910a44280004818c00a8a802019c2900f248400016400810500425ac40c80142000150da024ec08a0100621036a2a10440028320314243a011002414208058255a58262500400a0008621998005499048d04007104530400a81801a391a621900b24000810000024210ee0a21214008e9420c423d80160902086200445342012048d820e09828a021225454304008c594010a0388010c021222200414001816600c042427008911a20c0200107300050911050824024400010640970d2a88121136480c2200081405888498820890024ba008200101058842030c8243c81480048100a44a085020b510082400408206546050a20414062220884058c10240404a23653284001080a48481608043072cf088000290800c6c11c01510400940152904e05420090480818600c81000ee8282900c420020141f0030228012c194022610d0183048400a15041000854060f2080d851800502020207520c061a82008041206a001621085d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2585) 408 3650 87600 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2617Form4

namespace FusedCofactor2617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7668351634) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2617^2) : False := by
  apply PowerfulCofactorCharts.exclude 2617 7668351634 52 [(-2585,408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2617Form4.verified
end FusedCofactor2617

namespace FusedCofactor2633Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7637254476 (-1065) 2408 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 7637254476 3642 87408 (-1065) 2408 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1065) 2408 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,8,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x885004244048130d01c8c820108290640820a0f1282152023300050221804a280096061022402c11740327018cc2028541170004050d950920b4a0040c220aa7188024ca000950005036090006204165e118010397024c71063d2803400005c0c404c09b912410ad20088038a40e5243031122c900000000),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x182940040001548044110008920000822145190c00010303a3160209c01a10602008808c152010040090141805280020300851001474425a91400a454014327620401203400243a82c2606442100119040021d69800d0015c08833001400200112011a08480850000c818321ce02a1a05909804116645000184108852931a8a031003423a08c94898000106080640250100006f444a0c580610100029c108110800010341a001552e19383994414088a81a0802e40c1e0040c805050252c7304680400080a3012409172a218409804000683100a0068204019040072601f254321c23400a26194180cb4a0817482970121019008020214d25035461802126410781c4441048731e90002538248d64000000000000),
      (53,21,7,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1065) 2408 3642 87408 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2633Form28

namespace FusedCofactor2633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7637254476) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2633^2) : False := by
  apply PowerfulCofactorCharts.exclude 2633 7637254476 52 [(-1065,2408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2633Form28.verified
end FusedCofactor2633

namespace FusedCofactor2657Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7591194719 (-2145) 1568 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 7591194719 3632 87168 (-2145) 1568 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2145) 1568 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,8,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x1000e40820a52a005ce20064011483b604021008ca148d58a60102060010512044aa46e2004b0c1654014482200401c080c0d0042010448002486006261360b20c000480a090040030aa20400808988022200a1240803080088014a02a0a05c7810878c05a28d0d0a5c801000a049218021cb0c8408c21140816000520020415008002e0400600eb44028a525320140366584c5081619210444c1a98d80f1802c80008207200650534a089300531140e19990ce26e000108c28090002f200001020b28a810d220201110218800084ec3b2420008859020d4080081020b40e20b80635883a3ee52),
      (47,1,7,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x1286a2aa41010200458b102b16800440510c70406a20c8483c01090e0808122192603a08104c128c0045304a04d012005203b48a024848d4009414401720a6843021204e40002449c831300a050a04c0e8f60292040a8010803405142d202e0022284a314810152f828050ac008403360988c21401003650c090281228105626400110aa2604ca22029134000d40028810c5684040426c34308850808601808380cf0818d8c0713001022818053886061104881c2110d9400d0604689c4040840425040271494202269629701200011200844007dcc180804d02cc06246264102440c260270d242080092038110b98001962881b001c0f40c000608061044088d156acd04802040838419a8046820149802d141039202290280082b0d6120841a26006100513606408417902009a2010c40c808e30562412249040026628584112228680408269a8011c3201005608408b0a26089604692216100d1910916840420061058048e9000e2f000a800140a39000954a843084340042c6a710d080101c098b1002103a54200c30ca00a80101448f3038880c200584096821284c406450244308818e0d0003414685d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x188a000045c5080022022048048808104901304200a8a2080a021440305001601012049ca00010110808888400908012004300202600300128004800620003012860a818c00c0800000306088404002100018c58008034202184290282c80020015221148700050210842804903878000080403a58001242080800221002250081800c01100401401c9420a810500420230020a014054090110002200800331320e0106180001400000846184410048102810409000120822044008b4242001248200004860a008822810404898014a009500020023d008000000003564002400036000080003600012001356000000000805e2002000548029401c8901040a20880203090000209240061216880110220804000481040a0409004110c31080000940000c304038260660008022000442481501402820062021005040a82149401401004401800c08052200422000a082124000d2e010080000f0e04900a10842050007094422540020009a0a04a10c2021600800c18c000420010108830600000081801cc0a830a406000210009000a40060032020061002400848010888808440404029c902404034005060114202808228a80210640490400089009022022004851d10000288c008ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x800044910284220c5e0198c540c05c8470d69004700a74c040042004038002c0408d32729812415118800062440022405026ea0088312d0416a00514ac32b9134c80204004888a82000112490000aa100000410c013b002acb303a982e75b002211050c27440091c9a9744111800021650820000100c960400402001001802466000009020002600c020880182078806a9ec30124144028000040f804800c02821ac81781c2386102000402320900241c08048000881000410200480950010402188000820e000c01000208048290850100208c84010004a04bc4d02e004ea201445201509716f0702100000820004ea8010c9940029c031287d5724465820042d5282e0684e6896100c900814a00050c080083875840004c84a7130585030c000050000400140c048100860003000510c1402010226151a908252678051004000080085230050410014010038092106022a3099f0c29a352801b6007906828167117074480d04209268c958c6224248a9456928829c8901860b062c25834071460000000104304981a891c0a86981172024041000081088c0a2c500127588a027914096c6392130a888662160157850c034888e24020066dc7068c00054800810880110324052080800040014041108400080c9a4617261431c2400808277858c912c2062100288401000a810009088040001b0015002832e5994017a10000f0048801000491487a70002d51236000a00a0118802880018180200880420209410150c4388e943a359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0x202181004a58e0c00082608a42b4029000048089a0000b810522222c8041620c04410045000886960011086001062a040c14c82023202020cb19290411f06042c5048081081158404060001060230789a11000080c0601e42502035a014e6900c302801883c2446001210200469060bc7c43045a48224800c00d0ef81404655008a401220201420108470118098505e046093b002942540900a100216800aa00a0481180681305020416c010b0000aa08489528114808d00c9e44992a0e2085116c0288004cc22c8b38844b020c480a0140408751001480a0445072c0030026a80ab81c43801f2000420024408124e0116c10402c843a6ab204844090900202898021320810149313000154397241001c42b10c0a811084a00120e03a9c54000088b012f493a2915402309c024f021601b412014a42711200cb2000442322022b00e0148040044c000a640092c00981425112c980340025449780100114722201204d044c0d824c0706a42440613984402921ba480100b01418af0084003049c184ce28540623082184040214214c28602282b070580c26a0296b68300a821429008c005810600acc8140104084f0080281290808811ac2284400100650021c1e5c906857a000ac1c46e00044f110c1031706164188d70c0800201086082a01a840409d490603a70229211c52a30a322200c02f0801046430212480104210122061a4676439060198400610008c21878482c00101012328602c066e48c0811110ad491726908e00a211d108879213087200444083012a4054610a012ba5214824056461729110822a8b0d0829912005d034504307c424e90113183226840841301503c6d58204019c2209471a800000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0xa20053031040072b1e910900000ec36281ea220813e0228240c592ba68429a422000aa220080000140029802204321021800695da0832221001200041022002353051004233253060198008910314c05039a001220a000020244080000088005000650808b6188e8a300700282100810202400003009010900c002024100020480228002002001050346c3c20cc2c00a0400084003005004018800d0d82800189042e0a31222a1803636820416000002410308190020018028021000080023088000000a1890200020a08109413c7a200a2a91450ad01017301300001b4c401b0b98104c4000100042810021843203304012026a84ea004218408014000201064000000200082068441002010110800881001a0600004420005001462d1401760108141400120104082800200a80100c0000a1600004168800d00644268e12b4609458033a002202da022002e600d148316a438b21130058008b4100003428000180400a802000a0810402400141408403740145a3140050002110000302c004088008440402004110b02080020000001304020001400810c21002b90ab20240106602610c20040a10004000119040ce86c01196c00006406740405a85144aa28022f1e41484082820002048c28000000886200080004200a00c002004c086041200000341020b63600c2a2246283a1048c000a0d858008c010050060010800102801a19821e1b160504002002000a2009020004120200180484048060000120204080420a00700628b88c3688085300050008800000811202000028224002ce05019460448800cc03065266210045065620022041000240042226082dd4b000c20426102200ca00140000080222a8002212ca10b2ea4d18120a203e408222bc0a361b800004844bc6a700104606500228000000000000000000),
      (79,28,6,3,0x130b409e755186fd2f37,0xbcb802203a884008012a265704d40002404008028008699702490600a044404161915081051301885800080a94a4181a000064820804a1441631520ee83048d46000800409890300090099483c101a044700001245c19028360c8334800a000e20040061280588a408c03118822009c18408e02c08882000d300081ad0462228c0a545440250010485120804512868a120408c84160e1882502a800c1001398484480a082044039c60818b815a0800220025842024904251201c405360050402f0710400800090a4045345a508050220814212c400291c0e04208f0614008581080b040242e000269502160301090041a88a024016d1004a22880590f02020260401d6203022120010da2588044119019301880811802184000845b6606242240821019012468340d104648032a450001429003362054016840841081204702ac01a0099400230561421048181042a602002110c85600972809f214204001424740011440471846218000c4880c134890860004b849001dc28f40400c800810023b851e80801900102004609a4484300025c248028808e308c43000189104f90a102000a123a0008c0400422190ac012e5001182b0a108240c08215102408e055803401328048019b102a00b42042081a208c9006548a0002852112041080c8092341a02300430800108b6cc0c12c402208c80c980c4040803ac406044240021b4025114402c87810101302120083511404802da2201217000134a810b0188411e0c28010b02101611040a1096200148e070001214808a68b4a100a029b002820178388200404b0840492084a2403880e3040c5c0ad040011000273090890141040880720b070c412815400608041008a250d14240811906052a2a20128008242884001a6001035a08c445411004e0c2047016044400c2500b114811806231b06419a40050007100234088e0000248b8320504c4818004804ca41e08041dd06091a8c00100080003241040250a20b18ab10b0001015294830340222020b0c8a840828980050010d32e04920c01415132b826a0001202004017970044075108010026cf4bf618aae7902d0c8),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x114220049221001a0a0302046a507148a40c04c322158384408e00880240004100612900801822d40481a410600c10608780acdc3c8008701d830e46300215500010530494004702001e04224988231c7810a100114333400920014015000124a840a0018000542b423040410002c1428005c80309051004801198820580028052006e262efa082cc205412624076612c0037a80408830b40d8590020283804c00020530840548023860428640206011019252b22d00004a0216d4002260b13d501200e928a1543021268823466e011061855812420102821000220922410850215e49247070801b88980080022024113fc810044408e808d60694a0100068840002988205140b421048040988004820411001140c1d4090010f23414808208800004810020810322b002c00632000010501845020ab82401004091e48013011082404811f50806ce100c65405080a0890000441304d08166310081d022864a03d01a228180049fd5c10302e00c804890a030300005070c040d4d000004815000068325901e11002100003a060920924ae324084068080020a470010a1a0320401041200d11980520501aa5626440e0b0041064842470410aca0b423919001200c1440190042432205995c921ce8050486000208421cbc0a9a900a8904202239e604944499241050522408280019204010470046030005a054840020e1810c4e035498c0301449222001610802d62044800374266e282480443014049400424a210a2844779c0732180a04141a299438140504388311a0a6a14164185b00312a44d04c80458008049ba8a8c4a080a8f100854231052c424f0a91200090190a1a4214000868170771d210900440cc202a201001088122142c8112003302a3c292108a8e128cc023204441041a000000200c1298004053164200022314143601101082098c9a1102a1c0a01c052c0240d843040ea12a07d0827c8040000a100691900100149102b020000033190150102300201082430d8251d0001780e020a843d48930810292e92f061210003a296888050ab00904f0623001ae24ec0201846500482010663885800a100062a0a8025824b889382825404001218054085910380040c1c810e010020900c192952831046d01208c20a3250905c04a91c600c406904188008e04011212a410d0838212888366285978c57f4ec8d015ce164),
      (89,13,6,2,0x1b3c3b902a6b59502770f37,0x4b603c960c0880a003408b24314522015412cd0034229007000004801192038d08090483686c84410388024662167548903102e2086802104080a5c20002a02884300110930363801000c040100018408412a16510071c1a0e98e071d080002a8802536181026f0744641a30400340a0299080c4300c86a07284c00622100231245c038000142720104505200118000080c040106940094501d00000985028c01100000c21410a08d084001a84a841b3006f059084904b0740424b00a91052372025405648928a0083149308000000b0a004071800e203851d4005468c0520069a0a41801101e24e41b10029305a62100a9624096802235201ca0800a020802082080da90102e0000101406a1a28c101140436006293c601054180a04004044024090280d8040a20142200028034880c8000e88510440012c400a10100203188120800105004402912148800c060003002180460280b0146110832344810a68280005b3a000000c1c00848c13422a04a8c5048120c32c0043360e2010000534200cc00124200488e492165c32023044424c2005081910090000581400140669063401008000a821822128140468e5084458cd800001d890a21780448d61088104c5140004006a24000808510fb02192e0850a2864150200611162404002000c0002330cb420c51258b268d245182169866200018102001012344430020541302285083a4c206f845080804122b001000145190408841589100f422848dc00000d98d1108538b10140a4220c28a8000804016304b301400140d000048044c0850021901110620261d34249388901212400198021650000402303661001a61824090518a942a21641890801c18000000e6d0000a0b28409162608543140680a03100c2006000301800894244a0110050400082408c6020040428011a4001104508b800098089600a00022140228100d80a04812011010010280c1504031a4a30036101440418a2c2b2140400003a0404ad8082082008202800829c025622003481234a804232d064a0046c13923c04400c1282cb0025018b150015c50e023800d70100286800000086494600028a489350152027625044a806921017069049084d07b0066c10a90ac0010858838414218000044018a050c800005c05148014b0401018080000c40025051040272140000e01d1246200422300090a702b09806118084ca02816001062c1311707b2040c3652008aa000085c7038cb82c1c70045342a410810c10040101800400e36064844006108a02a00021d2808100200b0823a0460489573423312008e041109b0b6090490858e024c400900000700422160059a415402251461268816002808818349e036924c3c46fd594a6afd88f0c8),
      (97,95,6,2,0x1eb628b476067981b8b451b5f,0x1081060818ba011620a10045140908a420522108050195980b400e3241500004a1023940144803040189104a188a4e10138404e102d4a386a4020092a2144082215814306a0cc4000882442f0e10024016da2d48a000c3200a16026082a509040c20f0c2020024a4c1090884541f00e220c1502400134c633034011806300060c0131a21818c2c40e22102929084450006420244096b0e2861c13040a854801048e29b7423d88602201016820e0410052e4c0b1c300aa00340363088031804d00290646a60800088c44412b83b584083d40942180212008098c11a10b00b1b88a5043210e20251d4000158389281e02c6c003906828060954188a498222d844280040d280a70340a000a52900920a82a8880518d7136482219424081d098100400b18422004210981331c02609284090a01ac0482904d11623509980804259880e5018858410a005202a8e0241a1503125145c404bc040a7128325233400142226f1829003780ac02c00026643a344030a480410020a185050280a1440829c5014230900a640048210b1204c8004c80b90c0d19058232a002a298b01c0049846816200301140c54814210835444201064a1285080a2d79600001044a25015e72409804813c200916a53501219860244981504408b0a035cc30a7444aa0002284e78015012e004d0a984880dc24c4e000c98e025320930a00702126ce408110542204850d12c812028404e811288002600144132089320386c20498a0346d8080ce080400890e1289b90839b18301434108072483006830000ac0da100d0440904003280f448124091780a600104811058042d81a800060b00609270084161c060c6ce084ec8a43848801008398080db16028c9021b0e00648826411400320008a440b9010a02409a4585090221504488139b2420700286482652038c9800391921d80890ca859003a405400f390a20002a911728619d6028688110540c912030cc2405652b448021e40900c81273d405229104000034f5a080850a42930402111560842140951814406002340b10c9009c068ca2a002a620d04c58180e8099000990246842090013280486214051ca08114280a05050c282004100928601162e1b320001a01a80f6004a0c7b222140016625260a4728101e9011d1452460542c12038aa0240028410d08c053808cd210088cc85623445904a0901ac0280810a483201c6640c8421002210c68010040c85c081214c2309364758c50088aa0a824804252800281607280a581000a150da220c9288c1548300a0b04e001b1a03c0a48e0d400015c520238426105288ec68068424418c808024200c214815e0850d6e0ea41111888000832b1104a005900c60088636016003a8061c68193a5004103820b4040220308de2176ca3890400950a810641c30a386b481120013000511084a4a04223811a18c0c22c6401830006300c401e06631964001205418223807815108848419292002021878218104852a08320342802618102895a2db4012004387a1120080011982b06140d4220811462a4802012b0e295a0439010c40439288c290448c010600914014e204290000541263801680cd4c05008422502128848145100428234402e8c08304087eb628b476067981b8b451b5e),
      (101,40,6,2,0x1391b7f0d30552a832c3fb6273,0x187098804000189a01a24108000830876d840c0150870081a2209006001490580e015081f3a2a44300954700006004510140881180100042de0900281052a088e510812224914800400181044ed0000380383018680c8853408808f0981046a120403994640a305830050882094021980010808426985092b2b1020409a040da0881314321000a81aa02ca20004197a22a00a2347090a821401340c680240040010521462182400951001c48002030027600108d21d2221a80a00716a280c2849184028ac40010201070041a5890ce08020280416040008a648501a2ca102010012c06b0002da06834011008240090a18201041206c0202829818ca8000800540042da0a8062410a2082a000c80005019091a39004884620950309822008108010811850904d422c04080680184280022501521381c82002080c800480942aa0a867020081e11248860915c084a80c825102e00092b6006cc87504021309aa020008321a0a258818013a4b812005019010a84260245501041240400861224350226c23000c4000012b608a700302804230c644881001040118100169d8008a30605850000107200341222a4f8330484aa5204c4d71021046004603604221449090040c400b00440818052a380001210084110ec43169b4890061702c0200152025223c40a00108138481a4d10952890101f082342800c10e4840101b0209424a12a0a8c0626c3400010c108175e4c01a0a285000018948e500100b2004b005b0a06ca440c081216b806820118aa062200210018000c1b6800900689a8010b320960d0910a0001410b006111ca00044404e08c0a98b080128213c1808355002048238112030000e08a030982884c90092b838400c82260a4128322098010e0ea48049908a0c86028838000602440e2090200556080c1e420a400868ca818839011100029c443006841400028448583482668400ac8b004800b6c18000c00420022302a8c4020b00eb42408181129b0286d0069002680400538948c000050a282c0193d74084184000161b23018a82a4292148206c0401093841800a162087c04048a5484592c090e4084002811e2252025400201a0743004896cb4611b84410804240000e2a500c081100680118100484914221036031003104204759190252a9090660f92a22416002704000050d030628800dcb40040c40104004089131862100a0600728836a4000011800621b2205612243080101241040551203210a8404c0500240e92e400c08d2282c260800202ac864201057099b0036a48003a04520980a9081d44830892443c08020730a82aa148090009808200209c0e42540522000a10c00b008101a215904850c40840084080220c860548231089004e2c484c05000098002a08228412300a82da100150008000a98c0ca0a0201b024104020c2848012080440160b02da0006b01a4004020429a2c05093288001034100a0200839848d2c10070402040011a8a010c490a180a2b4700280ac2225c25884003720060200091c0045480120c23142504001001200b1816401420a84871622802a22f4c1000229a02ac0a80042614640882d8102c8102046a6a4850cb2108084000cc20148208850060d06281314ce010242b1040c878808816508980b0c060e00e00005b91040c00100094492224084538882a5040a00483da1000400c408814045100300007154806112a2e7c08540380d04940030048222c0807085401810db70860800084122c02c8c0001008c870c0000000000000000000000000),
      (103,88,6,2,0x16380e9115bd964257768fe397,0x1a307000253c062602ad6148100b460f001722288a04992550802545002608404008e030004802206532140875a082099d8424000a400400802af04804404411080411303b0002841400483000168458071eaa08803048585802a60420161125a4a9b008421d10924c098840922830a2127c32822a804c300008180008480084c43412208c01100c30002a40000260081089010508254780000010700860041019b59c8184507a213440129148201da15ce444024340e0e04420284003dda12a184c3620b28400211c0301ac91c4a20c094509321290160c11d11a610690720241c24ab802c324021190a05b0d07830f5005021404a4444000305825000020086802802010f2880080e049800400102d12810404026258000101000dc8804e50509b40234244240a84340208c80ba040410001001001878808228f149c2820220fc1a29da0a86014a00818810aa34100e000000803204c8004814d8401adb21088a92e49091840060880803a02f92820374244828d300d100056a8fca210922600a448c08000a0040416530004050810d0ad14068045a6683080a80c0dab440230c0749a0160040d88c62480508a41381180e98584a202010140240210c06081a6200c16092236e100172c02861801412180440ca05401048a0000182403816b88c40019c502518815048b400200c00008234a430008124c90101010020000250a31403200d58b927d1880210200684824402a040821a055044840000000020b08460401608c022c04030a0659a1044001009000900001000200318012308008450b0922d950424288125c1902190063610101209a1018220010014204401805180084004050c00045c4305350885488b72081804242688821e8176042004206046afd008030100088a20630004192022344046151e42044c036220398440052002c40203b02088084080300087c200000082000c828a518213f284222162c3600048cc0922a0964d16584a10840404e40414a0024070026402142400800424002ca88074c082457612cc10cc04601ac729888a0081f104d220251812082021b1444625d508c3219300100540d3313c3061840da08c28000004c000890202a8300b051043380acc5818a2009a25b0a6453813000366000380c002142808290800010a021b28871e645109a00040d0078a032880c0011000288000226d02302f01484b0402a31a048e4182311000410848d4001182048812004802c000b002110a20e1200040b010802531022180080018900508b96284106240f14f401008801321004a16000010a218202200104814820321000504400b114004b025000109110444004182410a0ad4881164dc0e070108888400ad1400914044000240940001060471288220c028050002024761516500a84170806260228030410504102098023028188002810e5aac230128a12c4000748a524000251914245410e35592790c0058e88b40104d2502b1002041898800c4c2018004004015a20001a0158500205000002c100008a0024284502423814081030211052080a01100d404001100500c4003491414421801010000310008000026090c0454a8242038020000420080d81628021845010381215162e76c0270220060cf941b1801204b084404a039880bac009070348320612cc14340302010001840041cc0300094401230020000414c0014388141008014880390140000848b8080061017585142c444762e830028f82112511a040481318424a600504000801a0a1100026819060404806015e40091f362ab884000020cc005884320010140214804a028500010800a0c240460669c7f16eea4269bda889701c68),
      (107,29,6,2,0x27816ea9821633397be6a897e1b,0x41b80c82408820008070098cece66b0903295022281018021001000525013092844802d02921980d00100a00b3015328022a07740b200c06050c1002680906d090c3108ce884820f004605100009c0820016406a4986c04205040408164108d34819218590800104780009008061c142a06158048100d1b0e50a728b72050020080004152c19080905b6d010801818a2920b01806882001832c16e1c10008260ec0e305408c93048c0240140d2070600c0862190a03060809e3030801289064008446c190043500e4044006a68a238a0004003c3e0c3c07264c8a38101082022080a0000324a402482a06b40402a080a8004a214560104c42a0e45284405a4c04208a11042a4001324406c1009100251780400a004c61a07084ad000c1414c4806004844429251079a020c040c9304020c031c1805400b10273d8984030000128066ce50102610420000439d0204f01e10082c108441324800040d510841046000240d8c21fc24010f080c20804812990414a82a8431010d001414184e222122a1514844c041020a1804941c60229914949c6058920540020e8414570000002410aa63800910108910148389a18822028807030000c3f09048c003dc052a047040502108a6015c68a0c140141a2c300a98008145b0040484c32028082e1360009b22472011800011a09c80442c529c01ec88038462c00400e4004a122370100a4cc190201d156200021908f098802921601392a101002281d20024846aa842c00405006d4d080948880596242404a0246c0984a800876050646481803040208a1a80a90ec08003067080405820000011102a6306251200da950a87214aa02904060402302042c00630822520e48848010a12a0163104044046d901064da2080d8222561087203320198808211c09086c0898229222c04200040ca704052469020498880488c234020420851060284519822930c20c90102a906000020852baa1081284a387010000f18e0402ac1448a20880322681021440040083087d2003491200aa77080224c8019260080a9201085062a1a80310541450584521500349b0c4400200021482b515c9704001014428001310a084208c42e4203005410c032290209402b0281402c00845075029219468d40910c8230321120c620030983499021302148200011e44108842aa38001a2a220c000ab9010a902a0559a11a428201010c800120050aa83710301100022e440300128b0102460c286010001618cc911c020848111acb001100d0015610030200d932130ac04c98020482003886c81c421d600838002000ccc00490488810461043688a0206424845960900100f0b0a100001000dc044841c185049508035080e80020a7c0242a0051170060407c04aec06f84450020010100920a4828a50416100a144409438b21a8400223852010424e1028a039080801348021030000a94c1c6442905284af08400940a007801514b40780d30008000b2022580440149269406201112094056809640b40081a9a54626220088101022944b48058000006006a45a8a251822808063c2988810222400c6040128811c71cd1881a400a4010462302290544442a02223600c06a0039822615344044150c4011858c03001a1857010828208a402c0d028e46291003500d20004a22140b420020e0581c204189a063c0d90050041af0204314114048120105a24104c80133500b3210048a21e7005841244520032510802004004a010640c3e20094a12013118008156a0c00410042476140e0980408440101c10a8820acc8188602803803481328a502094008a1c4e00e3920ca000008c802089013980036b6e0008cc080100882922d12231291089130090142082729004e1a40961880132c910008460004200adac3272000061c186c060011124494001a4016450d8491400080c917500c016286020a0c28e8680b0c0043e0005c500104008406a0684ea41011001c444a000000000000000000000000000),
      (109,25,6,2,0x1752639f4e85b003685cbe7192bb,0xaa2002291e10801a2d508a10246840841010160440018fa28a970290679c20a808c2000400a438310800284860f1418ac90110b01218c018024d0243e0b0202a200254c848b268f0020a808e080512400312809a6000e010c00e283d611100a450602084202020d38a271111918601000c685c9235a4002c0042c0d2808a8600d04313c619000010c188c9091340500851920414608069600608082e6004546a044e8011928e07a00182012dc12610010c1660c80700c20113466024003402708a003369000043a1443519030041a9231009889240e0801620c0521b48400060582420a9781428a0005030461d4281486006d90244341110a00208804600695134ab006d819000000d6082020b89eb0421c9822490632168c04c0044900400a428426047066a2420005c6116040348b080a0484a28915440a24a8887006113404c01400c486a000d408c211a812451b04845840840122110214227800a6089d5a2011916000ca4a0d03010012182672336024260000b99420543408440b08950220203723103500222460bd0120245c8e20008021220a2160c1020420d053cc9c0c4080823400860432e000794120917400329006a560a1200382244301520283841a8021e00a94421441384520034047a5020590041210019095ac084100568a314d819010096888029002082d49880600ea422822141c81e1905188800822050826d8403490100522352821424800205d6884e380a01548c104151100891c2014252198170200500523220e4063601214c80781002422020361c91c007504e9cc0102ca00802005c30004c028104c21ad082750050a43209c54b10022430c00488401b4020191818cc20644225244c88420810e0380017056d061450400858b920000c4240160c723038089904040121c26d48a0bd328900200018490031946c411211208c08c50000086189c125a8b4443100e08101208ea80c520501505110ce4010016c33448805144114b886001103b80024821a0955c0400b0a0540015028680101d5482c2092000ee04400308e944114500891661b40040139844505405025180ab882404083804611168ad241c8c3080000518818824424411b14c600490c00020048a65e82895b21c24010104c880e0627183401211800024e8d08010514305b5074000e0384082108991252211302198c0c4c02016c01089001861220046951c826128500572085ac219040a01900061d002008029a04019cb9057001c49c3602022120040f009942403630138226250050020740cc25214021c48804454104189540280e3908b5d02000921420a562250040496010db2085022080088c504c3c09c14220a212b803008c95a082004a0088b480404c0d94628b50041081ad484c004241004d02052f1016002510e41142114a803c200ac10e0a02540611220e002428352b004a600174482414f0003a610308016208081181c99e505821020418342282242008002389d1202405e8312220056046276020220548868110816150214ce80003212036627320c24004060582929800344c4022d5c8832800f22142044224010810d10906c51240ac42188158002b0918014019016443007088a9228115448a290902808689601034431d0002122b307103210a12801004910019018b4263049220c9c2106bc8e820208358000004c0db006a96454b00310088200284441611204db0030940a15c31060500028a140f4a82120d030001096c250182340083812488c804624ac100604c561142e100004b6600288720160012033164402180700983341840043241da4020c002f038a4c400b9102b1510033a080830034b0083141024c508050164484988c18400004c31e461058030a880a581a1001a0012d6249d0b18004030c4c4447228e582020210820305128044435e0a3801840380032c80a460012450083880a820078b2689099520022a020683e12059200c018c2406844049a8c14783090a0008460e1280100021880a821cf304a074a8a2f8c0011034040410810b120428855a2c00843c4a20022a80000000000000000000000000000),
      (113,73,6,2,0x1a75e89ae2121f33e1211d645eb97,0x1010006824124919020082600b681e08042000025120b0400638e3040ce00c0c408843818c009c04216111522900804010a02a02a0384484122a800c11020921a0935099182c004b528001420bc040812108e01d08019013848018b10d940020820101446630112620012a00c08204811831300070a00048118080921490515a3113082889420e0c0a102384100101628108a02040ed24010023020cc116441920080206e0100b9d4201e45808040008010409711812001b028f0c800415204300200509140cda9146190082300280cd00110000626050529402042410d210080a0430410141584501806c42501c4c210c0e140200025c2118820800c9088a0004068574804175a30520040923b0168406340900312b0184481000cc4481b060800c8804830190503206a28c7091000c01013028102042d68006002272298811087e0400a02140a6a4504840072e1a88812000117880130441052009010f1080003d50c04708a9080a40082001000a287728c0158a413102001008129018803901542141008802480cc41283299660000142168010029962114845330406c2d8050408090010140084c1800d1004440c28a0d0802d0070905802cc204c110640023000c02044100801875050482c8215cb110400e2848024c8044f80c2c4200d00c60024b0c708ab81240432480001480b520460021000028218474213053c02002450804a4c8c0c4c052018a88a206800d9204454c1020860002489101a480a004a021f493209153c082679004a00d0964009040001806008a858128061136400041113434040c3002d140a580188002964440401521c21e418400820d016a000591019294076010c0420008162008e141060080e300e4056aa0818465108080250aaa0109054123105108191f20f888024020b2012180090ac62a11a73124244086100400000141a004014b460000518290481d4045709000806bc0842400400443810109a200103148a002702341a0764c401420060540109110403202310000d9440945000920143411811085474110148000645093248041e5308c091202882822050518504430302001524820446c2908448260020032091084a1b110209254002061611050c5050220a08a02448188653c10092648513000094044171508040c416140248005148114d800046202601044484015030021401193702c1620720028946040022c84040e1100100121081eb0080048751015c0904a0c500003169401002c14020001004308112124672c42a31a84800c24026820120088f827c4c08450462415048402aa8520080845310c082ab5013806380803041438800340800210184037014a4c044d0012b4058208010c13c21c25401011134a0008c00d28145a00618101616044100013644300a40d0a880300c20010480134858029004f32081e544826497c20290028092c04489200030820419511024d800b02288a8c0250191818992900851200201e504421710c20a0000420031025680950000926101240ea88718692003180580211a180f91009920090a380104469d4209a09050570c00804110001800620013044190219a00d0487005a0085828a181110045800c19080140400480810500da1b01066514944234ca00400b42140000334ca40a4119809200880414215404e009c04a408040020464128d4018a770228004002080128084a887101855e0000847840480250411064008f4600024088ac3a7001090512b281420280103f084408ca2722003000b52102040a0640401800448718a2b0660504c060900898008306c0911980040910c06a460048163010b406e24810025062d741009750b010002088498008208c421d20002014381c42191c05211b00c0510d4140410410280804258412102014a5050323000044005980a00620804c3144ad98144850020061025410009878a06c00240c47481040080010080d13e0215ce80403b02008024c1134418820620040125b8102028840a340480410e20428183821488a08644629450494248080c4090002870006460c40902081802a40023244063311404020820014d8468c0090e404c0885c038842408101e8214000a569001a0c4c856482c24820441800aa0410910e02a02a02840100804a25544342101c8018c0e108811818039010638e300106824520000210083c0b68032080204c4924120b00040658a17651dede0cc1edee29ba1468),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0xc9c42401944426183320800c0230806052c3d210241000294112129024140b4502d80a010a2140081990c004010288d09904d087518621800618018800228c511122b0006ac01461930100000100697100a4f1c028440009004484033020288189002c134090d04400c100211811a900414b00b05100e035110142162429480a90884001c5b800000764f16601804301a1838404c50000001444d0000b309c04422264a458080a020100e500f40ca52180004c187509500286c01210022024e0220840536c030204e923064001088809404128008450030590a04180f320a8a4312a0a47001192072130a00120080288908190458802458a13090220dc21009018a9984850e408e10842880011a00044410aca483a808a0b5011e54008009908a15334991c10b00200030202502500014489480d689000105033828020a416c010704c0219e162440808a30400b20012100484043e18c4103bc8006822006781d3020820501800040910829541910403600a280010d201c0151302411340009ccb2005a2e640c00b00810005c01254082e248242900a190514508025218e4401840804004882a0060883d04490428049b08032010c40a0006a92930020125859001a2a014080089c08d8220064c2441a870186c42244101582000121390040c02202429b224e0d8400d0c080080ce0624182c021c102121168e8020438c2400bc809d04410c10008014c001500206b0081604c43616010401180f612c194b400031050442081803c15830c0020221032988100c4fa4c984005644004212c0c08a0d0040408c0b06c5856020063c10042440111078512414309d003101c000c2b2102200a284ee0140102419100000081189042c3b0422051164062a0800a14402008a02b40d282284a4762108b165808012015203252800c014170000c101689c0a9c042208a2940640015a42808018403a2a83040100a300756051050c01009114c224018121809110a40a01415400951258084204224889900a0428c99003c31026a6020ca0800489069830010a805148880c68442080081820e07302cc30000a020555050e0541013180028004172d04524008011440cfc144886a114054900490cd4106004000050012611b0804884dc0c906004120cc309460a008214014203c8016300950c006160563210000b40302042a89008083080f284000142e1b004a044041140110d281804620010414f22608225868001030400402c201481050b46014092030b14002104116031e9002029e4064600011d0141003004c003398a298900105a001612580c109001cce01700014014d21080a80c0802991120205926012c82681a0743082a1028f0080404288438046145058015000200110580a6348248185095a8408052548214849a216a24500204081a303402288001ab0c0101805482100c05c07804900000655040886951001098a0610880080420e1102584ca090145138a008e0014c508004081b4003ada1080154c223100c0c2e280a2c00010b0e20c52016110e51002a8008da1029128106c4731009144c04202500b0543140100082ea20c2c21a00d044148ca09080050a2c14a20c1011104501d6564400100c01804212c5022d00a684ca0598a0012005891240200209800b1d000c4021407900ab40dd083080098069030a88101038b00820029c1298092a12020800201ca41220370082a2a5004cd040180060c00e008511b53280888508800850a320c806903a28008020200488181ca49001a0788c0100048860920966014ca010671204622c80028c6211212200c22084ace002027414363c00104602110000a86109c830042c709963140006800018c008b80201a8e814b604000246181880018a0400802025021220334c8415a08444150c1aa0641744b202808250650880800843146900c4000c000234290000fcc8e4429c0020228040002821639092e48200e13090011a0508201a000618181907208d8001cc0c0000020c20189420a258530006408031009131208206131a18411600040816b6a003031904281501104c04e221a0442506963002005500d212084080010008d49220830700053026084c73441680f20080902446000112110e042c428204c048b200009000209432811b40254089d8d800cd07a05088800804486140808110301000ab505a880c139610d83480000244000809809152c7ba8108284104a0c8081018c52000405c0a063709068689c44810b1000191041000018c203162a0a08352880d5d000c0030420a8002924940b014508408210686812d04501580044003908039998128140024443b83400448a02c00421988029100408f1043462410a2089029e900032c000268116001916272421800020006512802a028800490a13484c068800081180334008770448180008008198045481c528a000a25244011489004039004c0d082b86420b402012160ca00a21001001905702201003c0e8864260051100730095918032880a10008c5024820112c0238099117324688808104816000700fc08120002000621aa18010b1c0a0501544180ac045034a1b805804d2689001064048031a0231221a0208500009058a2000505c0d1000a00602227000ca1610850a30114018e9140005089004188288350d0740546a2021010e2115d2800486030e042004ce0825a0040822c61430b2104a200803045502c420d08d00080302190c1101d100d0260244c03a004485f0088488840061228084488004bc2830c0041496011620a03992002082400a00981209980000000000000000000000000000000),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0x10a3200a46120b4c408254f1f20002540a058218401800004502c40a8102410100740079ec2b12802000030a0544788211a12884101804914050e08e4e4298544d60d1300a2912a532210693876000400c098a08004160002a031a00444120421200111a448e4003790c440120e985204a0590500008a507500042100005160409000844d15041001405b6812c824200ce0958722a040000151149944000300208129000509814a40296b8322001509040603495a193818a222804e08115340113905360611190114d884202285c78c0024a9a092824cc0089840000c0270242000a0021800667380580d004010a0802c3918059886aa02546301806920e450a4827460268091200061243106321020841000004012809020c50620001480294440304802002040807020011120000101a080191e50014081109448780d10c4c00aa54d044b01228a5d81a185620602302ca04081448052d0228202144c1304100880441000980300501020001048000d8805408e008011602c41412000030004280e080410000c907045e5c1008894282dd404011082a88349040700404221009000c008118342100a100422619058f519204088553058001746201200110da0da8a10c54069b740b0048085b004002088900806320080146201008808a2a1009c082042208040000104580805208410404044d013400002e000482014308880828020000005040187045830e5504b1120481704420a450080c38e83099b95801c33268030a40500b80104624000325109c93200350014c1a9a85448ca00162152f680501210e0ac3a80c83a2011539000904ca08080000200284880810211ad4008d502010b6a00622260c8246510050032150861814a39602e5f023a0041040381818020821280e40800880080c10908a02a670c0411841010ae7412c612080402403e2000004226a01684060004005e001cad010ca28964420c2001a883985010082b00918c0e2cb812412da03a0604a4e8449489a001144c17800802571a22041e8343121c4184074671360920500010020000000a4057408a3040089a080c022e112c1c05316406a03b8801052a050109201a029c21527a4ec8806404210601820200346a2248181201c004080000902102c0048040008580050085420a900188bc065e0215e6520844021028121a095013000508f80c013ba24bc8000b30a80980340083818024004710086802a0200100660b02084083911e0c08081b1445098a6306d4011001500600006209800100110804200480449492018c000009054111010858548004218616bca823309800220d50410809b80086d154c9b902c8d10a8020730891c011302311e244020054f3060a19c280824363049da489a112c36000002160864842a5c0a29421842e4008d01a1842080e5241614015a880053305470d842501ae04000142d83e12c01900431cec043801db80ac12804181016612099118561080cc08220008880488101142440260002800e202046a04a0040604234011000010498000e0000488003d820a100180121c10920010001a890010040043382004206821c40486020849081084001004808000e20600350400010046404484080c060a500404010600051080901a44001124080021040c0e026000009000096d1a040082220a03440f2820cf9610920f48441800c604453c80473e29a18a000263028060248122a204e0791000400100202004400a432f21115405b2012d227240c09002000c4048014bc1000204052004008a1084200984002108426810a03000815002900588a80030025ae0c14094340e9047860934c22c40918c8c04802120151255123286002059003000119000016005a0e600046a1020828140000020024100910a901401a1a0d8751a514000883521020a71288d140a2020041081000a8080422300019210001261208008b006470880020100500100380141a09410112042024004c0c0000081488341228009840006a10004901162c8225000c25330058047000d97984400b3020010020420802860c01501058024981c21013c8207502692330c8981000610d00200801c040421002062004cc08a0002200000630ba120a000408158a00420404c909d26c08ca8128e11368062c00042000c1100080000c2502910160242218110001044489012600210210480222c088100c960500301401041007002008049028080050540a45100828d1020000028107480418e58000f022b48509318c022464c140e121b13849211180a24300e08a0cc8b0080b0a20114a025b8028d4150d0584a052a7789201045e001140332420398400014a00800001885040408021c143a400238640802119020400008168204403004c8608048b08c871c11010281af03a321004010844ae2088100020c11080b00000e005e38220460e8606405022d6325200024a288104889c0818435ae24b14c3208e360876c510e40021064912225040118008183a8002e080420223020800308201105043189211180080000281000444242252aa0ec0814070ea088080c40780e502e51e730801b82800108120911839c300a00700321aa411d48a41062102530754240900000219152011a642600000001304000012824503b451a400800803040001030b6010dd340082210f48e9018650100c089041010280081010c5008104088622140004c60080200592012020204004ca085000140084089a041012801252b0001a0c043c110464101044a6e00a9618b1402084200610028120800090ac0300268111a2293032610a08d020b821a84844b800483022284005414810000218200900a88a0600804c1ab464236550dd028001150061208005000003a04400402d35c00801010200020020d0020108d804207980060220800323808013404212a05000320009016334c004100583ae42a826348448100020706000101242112100a1a00424185d5d8c587b5ecd3fc034c8521e5ce4544),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0x551e004101ca05542000d03604180a01880444407d80028e004800f411220444e4210084110000012247458231092e1201811d2004042e8c0085d652000809183f0802048022100510404024c421066e401414365808a0120680c060822a00820041a10485ec82804ac325801c80340024492a1418c0c00300000420042195b016aa80300456450c614c045c450090100f008320040f891308040201810a4a2a0c40408c008c028b0cb404028041084580554bc005835155806410001011200241000d10a214800d2018ab2931004003304ba020842208408214d1c081e02110020c1934836304d800a07c10280144016285040d22401251250288c41400012931ca22222000068100080c8b0858c4794a0100b28210012a412002c83b0110630c90444434028604540c046aa030c082c0201548081080c231103851020182a3068a40384c00212800502068110631239128368c000c100468e9900200612422018560a1010501400118a00688c0988ca4500a0c44c411540181120201828260030880450683283000fa408860410028830400e022229660c291805080a00008084e08ade00240533020dc30002408002143408c39d1a8012010ae01034a2850016501040a02d21118ae0085400028e0400023001ea850c1463001458948041545040c08044001e1206090160050d485024d811224602c0814c901040000c324c2c11a0004c0551211801161081054020c59807411292123812108a028080fb088620000aa0400c82008100006a78e5200c0e4400c42283143b28100c0800a43912c20c1080820002142418229a4b80068c68020078080a626014680291025022c04460014888c2508486208002268be108002081004674966021000e0122216810b6062480152a4486804a040a31441d6220400c423a9004040091a02818243b0808224428b202d10004068054004872004a817020c102a18044621023042020405b01d9a5062008100800d80418c0026c682a08890008448d4492005021608220808c0503300280d18381c0090d8981402ae264010004048906b00010a0e003708807020404908810a20528330038500002be030604b8a010002a01220090504054e6681042a101207020620ca0a01381221c0a40140884428203cb408310001e8402a402c0c2cea10001308000882928012043da8129100600288124048c00446086581cda42080a0a881a6201000820100c4236e00109403c5a03904d05178a01451200108042004030639831084c0a0226f044020488c001100000e0215180246c18080043d0263000801b13815880e028000018948a020dd31100c4181042680408040145c09a600520a642204c6440e402480148a10000c842888205d8029082404059150810118362e420180a441292494508048410104052803960838026c14403280659086260c980005608202900680c0db0080200494088c4442412848f0a0001287dc60cf8684800008402407004100620546204061106ba2c121700a4300401010089304a03030648800450390808504a7061b330aa42a0896100128003a0848000028744124506e84005201042390a4228000040401231803e0c483794310284080340030006001600810a04614f609183e00c624010100000a21284e21040250010bb051241170a000009082e000a400434882a12a8666c307290508084e051000893060602906488040401006128074241a2eb0443010231502300410070120108000090b0f9831df0a4000287890a412111188814900200806d8180b004a0208350000c98323084d300a601141b200e0834e00a5010404109008514924a411280c0213a360c40408544d01012084a00dd02088a10980004289400920138113190221328250032c81d1401008100b21040c11804465d82028948c00000a03808d40e46c0080063205e100080c1b1200c5420380000440018890201107b220281908460ce30601002100840024514028f4505904e02d1e01484003b621180402080040232c08a82808212d9c0d30831100189012408a0030044a40ade102400a4a08800086400042b9a181a012a010bc0004608169e020a110881401281c2240e4028298230207024042a1040b33950105048022402a0004028e9030603ea000050e00660a5022840884901020700887600382840006b048901000401323aa0140c8d84801c0e0c580a0066050188082208342050024915891080048882a0b1b20018c100d80080408023052cdc06d010202106204231100c2a041820740a9002709001500b0100045a0268a112208086e120c0a02c480101004ae21180102235c114628102900b0912a5400923036840b42224038004203349731004082000843e8b220008230908521888940031101a2052044a00b14032328080f00200b18b000e92ca20c121420002080841821a44e12800818040a6e1460a2118011381802538f2b0000408020980102a8000230886f8080a02884240e2424a441700cd1820150408434400c424550190002c41a19261800010404994081a03122440d920509585003404830243c001100818105154100948d140063141850abc00620001038a000150803a8c4425a02810405340050a2960403a8402400ac5ce1881614200081200061d820665012003da883908080002808500c4a18334a222038010608a00410308812f80060a60b0510088600320a0c0202440c01544119118280512988c8188b0028c4001405040428350c0221243002004cb8b1004180018b60a44e24630440b0205000a4200190e0128b062a0c020450e04462180840809540201a0818602ab1018151030a016111104986304406e09a002412a400420a68040294f118d086898080040b00002222229c64a4000141188a05245240122581050a34011400a041f02800d906360964c1820044203c081c59420810822108202e906600100464a6a8c0258009422845800412002440400041300d54560d001e95500d1084100a010169868a01880188101182a292840c02010086448f81002608078040480511d101943185135100600aab406d4c210021000006001818c142a49120016009c00d261a900a09bd09042c10020802a20830180b02402880d361414013b30421192010104500422009020087e0c4808002535d08018ba1010025c40c0243a484620d171224000004410804213911022441780090038a000df01111008c0280c1036058002155029c041003c5500000000000000000000000000000000000),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x42092461100a0202205409000ca100680060c104428c34a0374540166b1424060818868988702180002a1b30081a4826858331c0029204052408090050270a10001108005c3811400a00288004a08801051b04150400440101082200a607b00004c0409100250103c0001631200ba0f410000008a00821a0009f84200990802e1c40065048d4aa85870080200e68400120060022042410028106080bcbc441ce4d70420911e038014c1400c80400265140250008608000844c00201e000711ff0300012073000106685b3c0062a908c008828102104d088022944ca0002100104016ab0700bc0c0284e682528809110a224500247839804ce08b5900a5800410ce5030100800a041254c120140480094002022309083c11248a60c003601342c21530308040761b92404400229405299d2400c64b0811d0516002000040301d1194094a665d040b5ac68512048083028301400200404810d4864002260c6a640216363005926087208bb0020001288024146a1a028c8e3050a76809138100851227203410300202c515e004f008c2ec0200000081c02cc2030008d88288140072313814012089200512740426000000c008040034180590b38880184228a394195a22c214502a430e0b20121da81d8050491084122100200000a08882a021019c881d04012812810202800601000060a646b420041142405984201a400c11000005011302102810212900a61c83a002008880002542486020001131b174004342a098c226088c5049700504005c9090418e8e8280160ca600c4089406d0294010808034018000004e821881504260a50ac011011802410040401184430018211024100802c00017304118b04001002022a73049908880100084114000021634082808488061100049020123a058980000180e004898654a0d60098741619004040c4a22902cce5e199900054c2300a00111c05b144900082218c007488d00002060000481004d40845102da042008010610400440000102744a801513004548040044d1f43131309415316800001623304181400dc10002a200120502c100a0000422000888c38004240990210e420c042092000080c91003d030a01008501a4142204800020004984284032a81400603d731553da820e85704402444620008010000e8420080060e090020802004400a90294e100a2214ce40e0e90c358800241284984a00033000d2010014948c85100002002a2854104a508848145086048102000010800387a302822300224913830282169033ba0228100088e00000043204004490402a107296088d2032a0804200040100047164001031031214987071042481b50208028e905991c0000800223960404315082001405004a400c6881a0f68011306160f2860603104045502001406096133028a20107a5252055105c9429c27a8c357108000b3980958820840010538811708d0c08825394024413105025a408446a48181702a1468010680098269a0b314241000ac001a41000000101a0d0a2040cb580c00a800201836804061020809201005300900488008102280e240c0105041003614010000004e1014c0281921a00019e11400a09c9590008000034400006002980b06003351882405400106108948d26216700912ac0210810e0000529020301a0201446011245328f32a0812b072402046930110640080b000a0d020033600084a00c018a82110440177d041a490490a0002230e4900c68248860228e40067484d4070290010e0986951a200b0514e0aa06110a018025c04ee00870948016052600446a31c210220291d1814f09481100204884060360e8a6c206e004ae4694842404000048000a45c20c172258440001048040302a40100280c4824009810a0819808820080121009c0020184528206010270518901260382902000cb201200480c10000065002080221200250000806688a420b0884407a941128e2510482820130220432d302d02044c82404060066a0008082a0e000210906054a1722c2ad500891c9030cd50050001d08610200c16420d601621044e2a11099a0031800240020450404028343600109486088028c0c0de364a10730a80d8099480200a2c200dc490b4421882c0622014858244c944101900002c104040041000a190205432b52148009130b052cd456180c164c30500110086a1414422015808c0080a28080004029200be2e410148412050ea5445312230a2002ca8803c081003bc200415ae26123128c0000248448160c841094192b213ba6454031142440a86520c4509b2a18c022042c4b8082440289800020204808c40cc02268020142000148514079a8c080187a44d01e0870e2189a0a209900b601e18592014002588531800011020b40866281600482041200410911144c140911800e20105004408280108108318f0389b72881420032a20a0a08c22080511243c1210c08f300c3180a8e0405200b6425264132a03104c068820a129000124927ec4080260828e13ada400a514a0264401615e10a2a514200009428506c263049038817000d00c918403000000d34011402c4a001080091208069081c111841001220c40000872cda50601838844e05412100902c07108a800125116c04225e96902007054005f218c20000889b22201b3161e8942218c9503840045076120c4808942035648001d089664c426838040028000d400c64024a08480020066040020424011430090040010886c20624f146081491cc342b022484801c9222ac00400102808021c9d80a410002a829e201df5e0100c8601440248124604047052000408820202e0050040aa00118400013831250c0070a0000002010836002e10028249000861681030400c29001533412d6350010b8154ea03100150e82100085208400461101205202e88000d00a00610088001024525c0200484a0052700040844018227040a0010c0043080090152a54e2008c898726808240320f5488182200000103085104041518014824096180115408e54c00804109c0d100000000166b106da1056c410802074d0024014584c028016550225844002060c006010283000010611ac0b5633808581150386488042c801002441002002624420028e4220031010085c0413240958068002767412a09d18c00a25112a20104008420304110003008c12e480100ac04589b184708f8680540182a0230640147a06c6800a2008f08408358a4058404780500406304824d01c20832c10d409eacac1091f140804e11421c0660389a0b201402680201010038b0a4004460508a0162000442404000ca00442009838050106184026210544820e800a3258012102234b0ef0320a4800000000000000000000000000000000000),
      (149,59,5,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x12a6320110008a20c67800028000811210a0004138004840085b9c2b1044d6a2422205c02cc014b86024819210100932883e208823104351009131040042404a046808470940202880048000081020113326081281052842833000340b8812068820a440401881401802143410001040401022001120014002cc0028aae2a1242801030190201420003c0054c39a3a9901898421608004a04c540000044658a1006204829100b06200ae201662580a104d13869490106000281930b040b82c493821a0831c80102a010462604c00e508300110ad05a249464081175100a3024a2503001101c809472400204610492b82d339100000950300844858421d0015594488a3badc044840604002d1095314000b2714820e5446140015012080004924a0142055900c0900160a1044319249014121000412c3048004c0000405250597e1806001882300489c802111b0c10c3d0828a200042111a012c00411084080828020700101a200a21880089058018926021800401cb24520c002c850c020041401211c122de4903e11000c200c402398090002200618100078003020211e14160831a448e642105112200c9e4b44402a5a108006804011008440400340880a1810a3408003004002006020a1f244042014080c7291020604427490090000001e8012020684805854e3cd02851141010a00081e911800662101b025b008020024020101e0a141010100200300080041820070201114762288851006818171080841c000420110702080080f052009406000825001400044b16820808010d520830896901009562001310671050a899161010213200242a9c4044400240c312408860002810242ca4028b28168002c008826162013ac2460026cc024010011406002440120f0790423120010118290f10001212002140240400011a423c40058010064441109300400003800412021980f88c28134c00a06a62064150819c6392400040280000c7a1020c4000400610217d4a0008c08408d5298401a21918840514548187021801006b10090109080037858200420838a36a889051f56008812a3001c83001161120009401009080004126001c86a300b8254894683000541b881692c8045900a51d40b880620082052ec4801020800928890090300b1108015004a8223200c0800002400013004b1884012151a19028c290005080028d00a0013800064012900060c4870480346320382109244590c1ca0a0412280cc182464201051408301402010884421102003016a0246a21224c4080a41040e1a2c8e30400a8529007500810e220890a28240d25229068403e2410690604200e8a42f2000007c2293802298a61005030d0a8040003022140814118100380d820a004381a081a0808008804812b420910011421d1002146058880e3820120164e452104a1660160a85020031183000a020802a7036b4bc3b388610aa41000c004708c6c03140a480242902388154223211019c0808f8a920002368182804004c40111890805810636aa45013594216d407d600301004200c08e2a00783120906d19208932aa8400840001000b00089173140022803075052082128a4383243341037481042004096501a000420210808024440882020dd0c600141000c2600101020030004841c10921b2490401340248b2230b286140b00bd0900333000610180644b1c6828210172b36089a400c400240c148002508280411410240a100088a016020e80c048009402003681851000c5180440940341040161104408001882204c060819140260034283c182a010090046a82201823089e10882eaee411482040d8958201e0010040060f3102c1d00a9140600428c1621220504739c054e444020010c0987028105820009000294515124001220285d110184f0914121dc19002020119c0188c01cc40202004c1dc241448790c0445d0a02640012454514a000480020d040a070c8184000011139501ce7105022423418a10030144a805c1a046783001004003c020d48d8102094413baba08843c88620c0220ab100480402a0c1e0a5600320144c08301902208c0008110443401041601481100c51800450c0b600201480090180b8203402888004281204144100a085200094101200118012c88366a740420a0b1c691300c04300066600485e80681430a68622689201640304926c24841c1090006002040400321800414003185d8202088111200808420210002c0534010021040976041661260e128a4208250570640a200146744880068004000108010aaa648804c5b0482460f002a38818021004060035f015b4214d640512ab63040d00848c44011900100a0c0b6200024a8f88081cc044262215408e204a120092814601b18871001800412a84308e6e1e96b6072a00820280060c46002050a834033429042513934024020e38088d031420045c21c400448216a4090088008082c082c0e1002820d80e0040c41408142206000100a858605004128ca200e4a21f0000027a128b80210304b04123e010b04a25258120a284882238408057004a50a80106389a2c381041280811922422b1206b4060020442110884020140608145040213100c1980a24102829c184d11248420e02631601907091830004a40130000e40028058a000850004a18a04c2c54240108c6900640001200000818026220a900540084468060480488a480080040091ba50208023008e815c52804d1009a4b408ec1500060b1489520e8062b09c00324100808480401480024434400609c0062a40880353c50488ab628e08210020d0f60008484048046b00400c2070c0951450108c4c22c010ca558910818800295f420430010001182042f180000201000124e31cc0854130232b028019640a18cf80cc20241000e000010064844111300400d0011e212c4000101201420024240004784a0c404002462104f078240112003014400401201932003121ae402343208801a000b40a68a0129e12040a00030881246181200111011caa120006420404344c8a850473046400235480404b498608255840080820b4691000140052080030148025078080082070440210001c108084740c0b0045088a237144402070020c10008006002004040414283c040201200200806d206c04232000c44bc08002840414450a059e3950d0090b8202400bc0000004804972110302044a718081402101127c282030020010060008162840c2808816001011080440100b000842d2a0111692c980224450421338912c60834143c420206008f00040c30022000480ce20118021800443e0093da241c4240141002018509a0018251269c21000c203248c00d0488008c228022c040070200a0808108441001a402c4421000228a085e104186c442009c89006208c00300c3f4d0525050000190009061a410004241404924c61104283400481804d5021402924900008240540014211538209472680014654845a001030109101daee288914d54005c210d09108060548000044e65a0ea490431020012714809c0440060522920628045744081314922d05a84400608538019032310402a04009c6082c20e491a0e8106864c0a0003040494b0e45904280d2334023a8023468044a0902300428d311000001519029000814210c8c04cae2ce195001e0002140204c060500a1242a3aa8a0019a00140024400220401010400041614200c01408c0101128208b02408e816000660a10a5040a408326644020408000090008a02014871080b1029012100104644804461046208823e08a648040424c092030e94019a01d0222122b591046a1ced080109000e4100428424408000a0000f3182288004402632a4013d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-2145) 1568 3632 87168 256 classes (32,47) 1815 1814 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2657Form16

namespace FusedCofactor2657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7591194719) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2657^2) : False := by
  apply PowerfulCofactorCharts.exclude 2657 7591194719 52 [(-2145,1568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2657Form16.verified
end FusedCofactor2657

namespace FusedCofactor2689Form33
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7530849460 (-511) 2640 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 7530849460 3616 86784 (-511) 2640 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-511) 2640 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,7,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x116e40405004620e50c0002100c621103105a26a84009942610138111063300203005a048ec80d101624280040330204030d24a910036100201106ca191400d0251846620040b01080580b2802ab5000000e01440c0c95a0020009648025a090118230340030440300d8100800ba999447090002700970081c4ca108124c2280824245031000851090ac88703182116044ae20229042b01908688851001184be080a190602c002642480001c0040001f0d896183500842009c2642050e490114a2184017a1811050208651203d60420a188ad940001c680c810c8104808114203406805010880b84000a202240430d10ca2080000b062880058a000140018b32082d56585a20011601424444000044166284102c08404118c44a2100080605065001180252208480200b1230d0066c3405a30018009028b007160000900440505180909080098824823c168040130228d129828d30001019c020c0313c400400c94168bc0824008a3414202246851a200010a0120706011ad00808a40a40c4140c5100301c88b0d040c02a604420260080a029401304018a0112008c58080180a125451234a4080430a10026000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x428e88000144600011201204404400c540108320248200a0c022840501044014e48120201a00002111101088080901003080120042600120014800c006605418520300010060c000001030038c6000210008084542184042c01001912a0010004d0502210840a000e12880400007870248050104248001a5c0200402910021100058028020088030018108028205410a48902a028050400c433000401100022128000186080704c0020886188400004800090208140813090b44008811040061200004124800e448082051044010004000a90052802b000000000402f100006c000240026b200120001b000047a010000000006a00a5004a800100140110450208091300092410000243041044088011684844081408204800090000108c3088200990700830c0000a022000440100066318010500a02a048928415020a00840400600880200a00d0004420044a0102201d2c00092104050092070f00001008a4380028108422050590004002a44c00401a1010c214108080042000318e006040000018304400060250c15031001800940024003210024008600404808088404444200402c02024093940110405010a20182802092026084015100110110240244040311400008b8a108ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x14441484013c429c664200041a8101004502849104980500010929608766490260020282008428210aa001831a04089ea860380c743020640000041401000852000a82c0101514692e0300ffc50180d1e0c094029102c24b01000002404c001810004b4090100809c08204053000490d60835824923930b521112341202b7403e01418c909902009310c404267519d42980020448c010000b49722402861643004242030b40008502070380f220181ae6a70c52280a162101a44061181e2158c452c808730444c152635e88a540a1500848404c54715c414046496200c01040122880800448851000193018424b710e11cc0006002813a000044448004020000784c2130406125200000a0230b0b4232b4b0c02006100e82000251018001120a0d5608291f1c2a48040d4c222aa29890049314629492603408401200430302c0871960904b22817dd7020105c808202003d260006000900840822880803418021208502288214100080100c10800a09a1034c1040144001210210845a4004c00002091402258003901ff220201089120420c0fa910139000b8820c402027021160008428c00888100001922400038608aa00500024001401150160a0080042040a8cbdba8a8100a4589caa5809028c684bc43001a62100c8880600c4088001408160108a0043051500e085124c30fa4924910448703922430010104320440a2044c44060c23611be702100020006010c89f50324420c085120a12a4990212b831400070023a110480200000000000000000),
      (71,37,6,3,0x1164729716b1d977f,0x41065245811000108410818014110490314c0600219004488c181081804821c002819822134162080190006050081c20202c01e100813519005020431456a84001422010e0a402c09808d80004a002840401a59001140e004c31204a019a0038628102284001fa0480042051c3c400905005518003051903c188089b440c001109052001954440902a00231804062a0908a42106a208c850004962004053600d3008d0600090050050009088016e114108210003429c5101561330a7010402b04e02210501512db018001318aba2040c601000080220212026a031002114209109d005589880a03e2900201202080232a800a520112161a2881020040890619052709008d2000001a1889806c0a9484988044410121280e1000c440b4400b48191a9060c0204c40a6302406438208100584d04831466801108000892cb14042104802a22201428245105208040598014088420041011750c096e8a2a00c18840c020024430b065a508140480098080008d9a04c3d020020408a20513017722c41d2a01021200842840800340c80430c011a001110186d1e50006c201231d3440544445c40400102050167604112146100400060402848104020494ca18e22a0042818902a00c88e121a0615122080220905810cb216a00875406412000060284000422720245f21a04c4c2008a44b306204102d010400200351c60810a04a0801882481905240002811768e500410000e251a42032d7018a1c48008110214820b470004c49180005510d32020c0bc401800104290c48007620401816c53200178990b220804f106801400025123803d34021a40218501a0846b407004161904c03441d810048210280994a1a71000000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0x1300238314a307100336342800b81d00142c6913f00608041803f2245a9c401108802395a2e0c382294a51070c1c04841f54002af82120886258c38c70c6918402471105606a088e2429100142db6d0a00225370894815a812910ec0fc1166012019a20fc0006322ea05744c6002700c83d430af04c03881a85290e7094a158142585262c0d192869080b260560606a064d032c885052b5282844d29a68c022004403165990891e0261901e24426365409230c4902a6c580332c4c48c8d3300621554a0e247052aa843424130d002c32090b4088a8d09690b15110310481948cc4a60482385622a9418295446a10a314834120b04a3145a807198264198e015848562266319911a84842984f086610f21942381410b4e1cb420a072001b63050a0c6d800694a6926201192594a4c996301224480c69930704808752b840483850590d1016808b09a0a82c86880b404584d050e09010ea570809070e4cb180912240634c99294d24c402324b2949000db182850636c00370282169c39684140e214c27843308790ca1090ac44cc6332235090d4038cc1320cc700ac146290682416094628c2b1154a0c14aa2350a209032919894c0904604454684b4858a88816848261a005864121690aaa50712382955423006658989191a6600d1b2a0491862481536221123c04c3203c4884cd3460110022018b2ce5910a0a56a505089a4059302b0303503268184b0a4c581a3250d2140d429487384a50ac08e01907a8615e0980700031917502ba2630011f822cc024033441f81b844a40ad4094887612200285b6da140044a1238882b035044712110c4b18718e18d230802420faa00157c10905c187045294a20e18382d4e2008844011cad1227e00c10083007e44b1a14005c0e800a1636600470629460e20067eb22c742790b8d135e)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-511) 2640 3616 86784 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2689Form33

namespace FusedCofactor2689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7530849460) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2689^2) : False := by
  apply PowerfulCofactorCharts.exclude 2689 7530849460 52 [(-511,2640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2689Form33.verified
end FusedCofactor2689

namespace FusedCofactor2713Form3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7486370306 (-2695) 312 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 7486370306 3606 86544 (-2695) 312 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2695) 312 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x2c505800160e302218448144c046429082d2043400860223819e24501002a00a618600854b8108011a3207010021611cac6840058421842a55200138a050002a001e8e0012e2403410c0084042d1211316010d0892c40d220c8a1a20420d401009871002b2c820402c28891043428cc800412489048d418e20260461008b200813d04204c0d914010c00c8b042090d61a8200281288093810516803250082c402b3043820408024166ad5162204410c020c000605e07001b0228d300033a11038092002084961c80c860448104c8c48c066816402030677c0044200910000901d28d2c88085251c80414840420404722c40c1600536110870224110c0c2394030288100191c06363021e603820300c202142218586c8404042d4610228005600059128088a640c8aa110004c8d410289028120614d8010050862320d98042006a140283e950102518a4288800e80968514058021002a0409280de2e0640a140a019182724480004e409081842ca09d00450520056242480a25b809400901640a41944006290641020b80c9308902020e1210078242608ac041c6114044002d1a811a34400810104aa8ac29022b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x72a249048100404009800244020000c44b008388408141805c60840d04200404469018203c02020010281280000d00100000028003400100000400d40b4044085260d50001008001100090018c0011000050004552005000e12404c62042100d4d03002280448080eca10044202494244007896408821101c0440042400801180018000184000020118101010228858ac8037aa0801840024618000000010241882191200803948000880400c800024000090410108083484d000084430700042010040060109d441860500d0000404000000012306120000002420221001806002200004900002200300c0042202120000002430624000000010110005805030c115c0403001004021004706110800059094080840410480001200009801008800894e0080244c2088120400000000c3320010c0082af6009a8d08a204040404402000010c0000c000c40080121003101c04420881348f001121492021100429b80809100a20060595804210231901243800500254100050000440018c0048004400080440055832508110148158010000040016000a000000400580000a40a040020601e020c04b1101002105810831d00c1408108e0806911000020112000c805010040904922a708ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2695) 312 3606 86544 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2713Form3

namespace FusedCofactor2713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7486370306) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2713^2) : False := by
  apply PowerfulCofactorCharts.exclude 2713 7486370306 53 [(-2695,312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2713Form3.verified
end FusedCofactor2713

namespace FusedCofactor2729Form5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7457080144 (-2679) 520 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 7457080144 3600 86400 (-2679) 520 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2679) 520 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,8,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x12400844132078021283128ac2900cc093403241a00041a490008de1a00170201188205026b16205179020201022423640056c01a00440701820230200909479063710400009b0070200d204009728001440118944840b0810151401218047404ae0124aa02610a10822833a52809500812004aa8990882145118a0070444110120424a29080203a42344081901180060fb261b022140b028ca0c052440a3902c24a00008452a6457c0850083a690c5001070204823a118414008b142242208601841844296c4040c180810b808602805d830880cc070100c282012432262185040680000000000),
      (47,1,7,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x2201a81cb0df0122100408c00110082d0419849ad26800022466ab6850638d813846300100010280085015140459c346040560008050016401a0100a0682998f430100118190020122080088048b40000ce2864320a403410001610040406846008404214040191204ac0db002661325620e4048602a2a03512f00830101450000041157a6207454120120104ee099040115d019700048704772058885541a3842222130130001000030800000682825394080446acc60388b368d0044a0004a519241430ad064949804e8a0321e4c100069a385000903000900c0300012040220581200000004a6c205018a51020002010006090000a81c000238500648d41c280a627024c80e6100040402288482420084080204086808250108000120a6408410882002002c522ac4a0a188004700480300042009b000060a2000210408410840440a370512100a13283005ad6028634126600122008001086c01508913e06100053c0f4250a900000001d2006c4240ca28888a0e52002010808c2202883289b4c204a0a2081100040145043020010042c18000041800718004046fa28068c2a000801400a1408210422b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x143020a81030a000103402000a002c15450c29002008012c3400084d18000012054800025501401100002994041402820030422460000004212b004406051442841000254040b0184000000714600c24210001400ca404090c0482008418010304d1020b024008260c0202050510c00004515050451010441d0008000080293400981000011114065020200580e000148682828408410212142011a320088010008022640110306801109006110218010102110412160010009030283816000000680240011e104410a11461400080122041400980500c02a000080460c44008020912400550012448200801118310080002a0180500c8014102240080014314428411043c4001200b000000340e0a0604800400342410442040400c2044300484400b060440132200800400880262c402142420410810a0a0b094000380d00202053014444000040c80164a00800008005c11040451050545100001845050202018320801206820459060400c1080209018481012980140004212180314700000010c06810152000410a114503011006a42100000031221060020a0141014ca000044014055200009502400000c590800161a400802004a1851541a002800201604000286040a820614000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x19418200496084840c9400501410a31f0000ca48036284c8400710e14502000518230e74282011808480094c2a01219006420b8200448824c21422001a6b230404080c401638100081881cd4f100400083011b0be18c000550b832000c2084061100509c48850300100498339408950944c0246201082c3180a82404805907190a210808311061081a0809094a0a55a802418088547004180015094216c4007100c2917401910104101490a12aaa0008c0bc1520014e3100080004131281fc620182b0c70140310800b80c40104198889885822005208204e24cb5121046034a001020111e024814e000a5b040113028a200d0430a028054124a0130205003a422204c5808a0c08800a3509a0220c804d82248120d241000688a9c80243006064290581508188004022b017602164e60005834016480420e520110428c2c01430110c0b130c041041b31264100202260320a82940a19204108450485202001f818252a090260040343502005144419080d11000082814ad8071c0884010700189a1288028b0200129549196002320882506802283a005c0f1008048575800880c02049342c144d047000200832006325024e0010c0c12300802c20d412c2480a4a2801801c108024e401431a4100b0081c014b01cc2004086409150f42100814421c86e0120100910b122540101590288410510282b1c3140020492c614880b3024000d1510021691002bb0280891240220483910285100b2900200c205801b25c32c000041d04c60c00000000000000000),
      (71,37,6,3,0x1164729716b1d977f,0x51e404008a5084810c3309d43008300080680c10113c81444208d0250780415130050a2a8240120113284a886000d8090803012578e8702900482009244088849380154880320210814b621010808b14c4c28630082324200c8a08421980000c2a8400028051c208cba064c201a40110303140b442150024c30808102a8c21008a8c088481c8c860304107c200022304088e40440102c88100c021106536848d119009c0c00b840110701252864816050024828046b11001c201304044004038062361118100391510421810b80200202c62a2110a2ca220c81048082c1490d0068003c49800248a5004280883440e1d381284211120008404902026956830006066646850242108204080021084024da2244c50c05ae8160005001244200b989022820c00040d081000c0427c306201d04024d2102080c00b0882da200c21220068012824561a80f9010163a008415080e460242408c10801280835008b0419844016b2128027a00850020090c00440a812144587a40ba288021002021502b0001a12028a108082883803541881214981c0090200a541810806001205105748446d4a02260200848026b006290320c2001a2484586404240278408810812d4200420b02a043a85920a0144002050804904881c82c40106064138808102e40c44428206a82209010d185c2010440300c01c3da101132100040049a61028400041e411a10100120020434f8ac1614903442110804208610131c41380810020828a60302481828006479480aa00800449b00500019c45440830004104ec4410026c09012062002456940404623c2000ad80000a000380059024aa902815903a00ca1800c00021c2c8201d1021020000000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0xa20053031040072b1e910900000ec36281ea220813e0228240c592ba68429a422000aa220080000140029802204321021800695da0832221001200041022002353051004233253060198008910314c05039a001220a000020244080000088005000650808b6188e8a300700282100810202400003009010900c002024100020480228002002001050346c3c20cc2c00a0400084003005004018800d0d82800189042e0a31222a1803636820416000002410308190020018028021000080023088000000a1890200020a08109413c7a200a2a91450ad01017301300001b4c401b0b98104c4000100042810021843203304012026a84ea004218408014000201064000000200082068441002010110800881001a0600004420005001462d1401760108141400120104082800200a80100c0000a1600004168800d00644268e12b4609458033a002202da022002e600d148316a438b21130058008b4100003428000180400a802000a0810402400141408403740145a3140050002110000302c004088008440402004110b02080020000001304020001400810c21002b90ab20240106602610c20040a10004000119040ce86c01196c00006406740405a85144aa28022f1e41484082820002048c28000000886200080004200a00c002004c086041200000341020b63600c2a2246283a1048c000a0d858008c010050060010800102801a19821e1b160504002002000a2009020004120200180484048060000120204080420a00700628b88c3688085300050008800000811202000028224002ce05019460448800cc03065266210045065620022041000240042226082dd4b000c20426102200ca00140000080222a8002212ca10b2ea4d18120a203e408222bc0a361b800004844bc6a700104606500228000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2679) 520 3600 86400 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2729Form5

namespace FusedCofactor2729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7457080144) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2729^2) : False := by
  apply PowerfulCofactorCharts.exclude 2729 7457080144 53 [(-2679,520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2729Form5.verified
end FusedCofactor2729

namespace FusedCofactor2753Form7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7413677559 (-2655) 728 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 7413677559 3588 86112 (-2655) 728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2655) 728 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x100910890084212080412108c018001803100c018600c027c1a108583e0050a00142808a08024010510a005028014380240002401c3558a146ab00379a0059ec000099026400320d5294ab04884400c00884c4c9a4259322026400009902450040200a2540020c1000aad16124868b408d1b3362c400060c030600400db5eb6c000ef801801f70020a084141028202108404158c2273910c632100000084d8401030200865b02e0740da1218f0c3c6120ac495a92350000434b080038449b0d9221812110022120be08342c107c91080000422740008910002cc710b34238c388e500a711c82ca53294d05c9181981893802801e00500eb034242c0d6a228a7945115c4462646223a05455ea8a81000000000000),
      (53,21,7,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x1d202084d8302024009c0000020110056410a8482428111c750408413082081095492122434100000042052400104001000000264008020002014004441514688c0405014210910000000800944009800006000025240c490e100284a01c038254d8010a2b40090a0c0b40050303430305505034448034451c2400004400001880181800100000860100000555a2a8108680b2870801c21c046012010000100080831a440001bc68100880000100482000101081021800160498302814181808042000400201115454810441c8222402000000010034000029002404200001800201001804100c00402000c000021012004a000016004000000020122209c11040951544402001000210080c0c140a060c9034000c204084040002090040000088040b1ec000112c608080040000402403101c21c00870a680b0840aa2d55000004030800004000c0c008c0000110000121c511600911605055060616060500168182848016a28400d9520e01c0290a00438491812520000300000c801148008000000448421405010188b1454111001402000200801320000004001040012502100000041612242495484082086410810571c440a12090a84135004402000001c801202060d9082025c000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2655) 728 3588 86112 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2753Form7

namespace FusedCofactor2753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7413677559) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2753^2) : False := by
  apply PowerfulCofactorCharts.exclude 2753 7413677559 53 [(-2655,728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2753Form7.verified
end FusedCofactor2753

namespace FusedCofactor2777Form29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7370901053 (-1095) 2552 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 7370901053 3578 85872 (-1095) 2552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1095) 2552 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,10,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,7,4,0x13d122f3,0x1005e8030430c202050281150180aa54210a925801a489303244211884101a1603e000007088844400c183009212125204920410249021242424a060c18011108887000003a0342c06108c420126064892c00d24a842152a80c05540a05020218610200bd006c2edd0c),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x102a2af54540b888c4c8c447511453ca288ad606848581ac01400f0028079230330312741652994a682711ca014e238638859a11c6280011220005c884000021137c10685820f8090880110907089361b244300021a58400115892b5246a090c7861e3090b605c0e81b442008181004364200000109ac61139c886310404210808281050420a0811df003003ee0006daf5b600000c18060c008468d99b16205a2c2490d168a001060800548a008040144813200004c818993484b264442200600442641aa52956090004c813200106f3400b3d801aac50a35583004800048038500281400a11410048020a20285000a1404f834210b07c00600c30060118030003006210904020908420122112010800000000000),
      (53,21,7,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x2108d000ac0904020082b0c06095c0808081400314360209e0c054200104150a0042418301610c88053069002881801f05008008460128282ee00102600c30202412008540e412950052004115007106c6002128000221e69c184020d02424a02100042994d88a4040481063404220888c050408a140c54c08204004820115a081420a44a01024002502784826180842341010008200ba48012208232422340502000886024d9109022a961d204c100004480482141112140019c100080608b112201c84840600cd0300050400888908061002380a1005346200418545489080a28320e0836240900859444008c208120d003788460852e20050908a0ee10848000010200049a01308cb138b00302a004194411c0041624132540033308c2000a0040148c834b548340208504801100b84851809828004410a8ad8108c0100a206e480b6150000850026046b484014102004d00004249e01287300802a2a00630240002844a113081230c81300280c07403400550c026200d51600201b42041b2806202c000400018301187128e003e660840a0042806205420496024c020134840388c011213908f08900022b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x8c00004820818304c01680320111000a002c4c00034000042214400238009089000686100008444244016011048210044018812908996894e000000100802ac58000000820041208ccc100880014289042a0023220a48c000800880010102c80308018081302180a001405000290601090802280000848100e10032d04a40080c000c4044042198840041484501202040040011400050ac088c021806400c40840d0000140984017680259800004000169104820420104301088280008908380482d808006000282400008a082631e0038400201021000109b810819000044004c0c81c88089c09819001100004c0840ec840004204020010e003c63208288000120a000300080da0900e08488000a0884061040210209044b4000100000cd200b74010c81400005810811801300c2018881a8500014400100102024051094100108cc210110118001808012905a6004380409080000a20084840304a000501400280c2064080c0086009a04040008800800189282262002a1048a1400088041998824100208000000d1aa008040000003948b4c884a408c011004209044034011211108000430b0004884800e200114221000016000191a00280044402600b4019060c082090000188000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1095) 2552 3578 85872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2777Form29

namespace FusedCofactor2777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7370901053) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2777^2) : False := by
  apply PowerfulCofactorCharts.exclude 2777 7370901053 53 [(-1095,2552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2777Form29.verified
end FusedCofactor2777

namespace FusedCofactor2801Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7328736298 (-2001) 1960 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 7328736298 3568 85632 (-2001) 1960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2001) 1960 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,7,4,0x13d122f3,0x4900248e200047982490642842141001e0021220448048484824442226a8000540c46230a450289410e7083018060203861c081c30e060300c04087384148a05128623118550000a92221113090909009102242003c00414210a0304920cf100023c92004913d122f2),
      (31,11,7,4,0x121d47b7,0x100180811002001c260ac63010000ac052011002c1e02c4050040060122280081300200918400003a5070c452295c101005eb8811000a02b86146022104054e5082904003050000130828410140070484cc800fc4391e41049a3099ac040124050108ab22a300b6924040012310d910648a04cd4a6de2b848),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x602128601145a201b880ba0912410350040481124c5ad03d0200421184088054503508a16181a144854530005711800102008a88302a80840820849158320a421047801030042494100c0110690403000020024823c05781021000c071a4684080719810c39c494110109f0840804c443001914608e842800c0898000894020f1511000a02129a15030224833026700871068b2d0c0211b60099094a2036811c4b2050180c00d2040a0b50740011c4532c18c8422962e920830200010048084c883290420474c97420400010040c5b8b110504260094120400a508805c2c00501b80000000000),
      (47,1,7,3,0x4351b2753df,0x4308206004501a0500480c8004401903460009640039201a182a02108a208012980a0148c0940042020002e19610000241095284014601c024660610006811c2a4a040220104d346822a1800104058024112570c08128600a08a00845400787000802080888630090041208420ca2641121c0a0b50150a22240002340180a802360443c088890612440090082c0021102851a32710b440040288011886080102180091c2100609e408581197205a0040122190f20420640848cc0000484b5102082835401700200018aa129801204060c0140d1a0292001420012c22421a0c148d04414c2023012689d0002f1a04404413190044040600a00246329a07300003428a4c115b000a4420303025d00a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2001) 1960 3568 85632 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2801Form20

namespace FusedCofactor2801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7328736298) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2801^2) : False := by
  apply PowerfulCofactorCharts.exclude 2801 7328736298 53 [(-2001,1960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2801Form20.verified
end FusedCofactor2801

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table2561 : choices 320 32 [2593,2609,2617,2633,2657,2689,2713,2729,2753,2777,2801] #[13,7,3,5,0,3,0,0,3,0,19,3,0,5,3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,0,53] := by unfold choices; decide +kernel
theorem exclude2561to2817 {b k x y : ℕ} (lo : 2561≤k) (hi : k<2817) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table2561 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor2593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7715596190^3*2593^2).trans z)) limit
  · apply FusedCofactor2609.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2609^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7684019325^3*2609^2).trans z)) limit
  · apply FusedCofactor2617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7668351635^3*2617^2).trans z)) limit
  · apply FusedCofactor2633.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2633^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7637254477^3*2633^2).trans z)) limit
  · apply FusedCofactor2657.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2657^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7591194720^3*2657^2).trans z)) limit
  · apply FusedCofactor2689.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2689^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7530849461^3*2689^2).trans z)) limit
  · apply FusedCofactor2713.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2713^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7486370307^3*2713^2).trans z)) limit
  · apply FusedCofactor2729.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2729^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7457080145^3*2729^2).trans z)) limit
  · apply FusedCofactor2753.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2753^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7413677560^3*2753^2).trans z)) limit
  · apply FusedCofactor2777.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2777^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7370901054^3*2777^2).trans z)) limit
  · apply FusedCofactor2801.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2801^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7328736299^3*2801^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor2833Form23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7273444312 (-1775) 2208 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 7273444312 3554 85296 (-1775) 2208 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1775) 2208 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0x925600cb0416221820584580006bd4a4060c10c50819e0cc00a80a22a912a059104e152604007809a0824ba0ea001c140c5072249300920266290a5063010cfacca0),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x1e4091c500c0a95c90006900501a489f002044411b70c10710230810002031aa81441262481006b070a29a90380181964611001038350180040504110a00414084008d0944c6530192008200140e32c00b80444d8011000046a44144e100838043a028a9c114109403a220212046020005190009c00cac08052624100901884420004801009924308808685b08032b04c48701052003410405201c488424c9100076a504403000a50098109090514000028000ab0500981c6e109001444110010a02e20542203220200a4081052170890112a3042284b06822840c0a040304180f00000130000031a9410043080400813058c65a0248023000443001412008490201540040040a41800030e082097bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xc441425700c801104a20c0021308282d40e08648014407d480100810e48808500c17885140152244028800e0c20b24300085622238000258810703a400834147403011500810204062c841340010268829000449ad3050380a410084098882468011488400a1058280130600c75900080233513012950894152880085c2002104109e108181012c098650a0681a424446128c00e001cc1220b00a17a09400248440c201081204aa080700840d232d0010243b30091040481838049035081164361c860002c2022b02823800249831021e32a0284400910018530060902a60431098000065405402371000806120c008180b0c44110902012a4032c45ac1032002822110d04122cc48400880091cb0810240080266d10841083880e0003110910106a101216a002116804022a12652838210042101148402a002005c0e38482100042164169481a63448040108108418b41c484001a90404191881404804e22880c1c1620231084aa240434008304c49009820a843115d0000301401e4020d02602740011964a01a020400888101d88148068641801130580a0080028733040118290103e248812c00500809800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1775) 2208 3554 85296 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2833Form23

namespace FusedCofactor2833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7273444312) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2833^2) : False := by
  apply PowerfulCofactorCharts.exclude 2833 7273444312 54 [(-1775,2208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2833Form23.verified
end FusedCofactor2833

namespace FusedCofactor2857Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7232653744 (-2345) 1632 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 7232653744 3544 85056 (-2345) 1632 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2345) 1632 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
      (53,21,7,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2345) 1632 3544 85056 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2857Form16

namespace FusedCofactor2857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7232653744) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2857^2) : False := by
  apply PowerfulCofactorCharts.exclude 2857 7232653744 54 [(-2345,1632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2857Form16.verified
end FusedCofactor2857

namespace FusedCofactor2897Form31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7165923556 (-975) 2728 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 7165923556 3528 84672 (-975) 2728 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-975) 2728 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x60000c0f6a722b00111000402001204000675602012c62a82020cb8269d84fa60a8a3e90240000502c4e280000),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x1a01e040ab440801022025384465100854005281020c86b850806048909014048a059040199220270c005029200e2991006065401b004091502130c04188144500360018e0c60844c080b0820345200320e8041508880485c100046b07208a0a80414b010a08802394b390001285800158804301921d47b6),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x11310c28203418504024860440660380810c0500bb06060c04085c0308852d880921104300c2082801162858102411d08f4d218a0020a2be04280414000108a54c2051c81612605194180a4930d8110a052023000c1f61d211a2040c8494521004382220880900428a2314010025544c844a5012a01020508411419dc02495404c290c023a0255610202a2802008c4a24208012e500029803810069006e20800013100484a3c8380e0304046002b600d002002044846c831028bc810131040a04d630d000b81008834920011b9a01920d000158520198123c010941896480108826400000000000),
      (47,1,7,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x1ba155a00420800ca81058806030003b0d2880010610d9381958908401229882258822085960b0a70000102404143001c982a2892210185c80008110931b000641098c848a02008204a450406400024210ca31909300c03302e0220162800101000447880c882006221b8031048c4118c1081f18a040a5105e0a480e0186cc0020b01020800510d0082a94c914b001960a3c8202420839621899804a2505020a04395c400c00800341469080289a110040044a0551a8101924004c132b72a040d8006010894a52b924006521002c9e00207c58240607c2204050282318004055810908280040142890000b088710020404000dc3000851002830821412c290503c04530880fc0360112228030580218011020080530c20412024882440c1084080920421209600080a1c521430e016498010204016015300580010040c2129800a050062015808809c811a0940eba10020714a0800358442144004183200b7480198225b240c00c0d04c480c816004400a40d31050205c125095160000081a80284244b14214544c242344880000804051029000e44008002cc88401840804511910847454088501c0420640000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-975) 2728 3528 84672 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2897Form31

namespace FusedCofactor2897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7165923556) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2897^2) : False := by
  apply PowerfulCofactorCharts.exclude 2897 7165923556 54 [(-975,2728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2897Form31.verified
end FusedCofactor2897

namespace FusedCofactor2953Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7075039515 (-2665) 1272 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 7075039515 3506 84144 (-2665) 1272 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2665) 1272 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x92c56044700021104c0841858970002d151cf112a02120b7090a4000644a6ac088460011085100c00860980440d90e000d1422145800384d81100c8308018045084400310881ab29130001284876824202a4479c545a000748d0c1081904420007110351a480000000),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x9c04901138900806434440d0c028082e0042102b30200f805001888822b486000980501c0c2256814200020d201828c860330d228000245d90940900248c11212209022e40b1c880224060a04061d094317a002284081060ac849231840880284186020038400098c8c22151230c020a01b028812400141c808728841660d004882c19c00e0040c04c009900451184260ac00000324d28007a400214104140a22404a04862c80858c090050a55400224018504a000940683888007482854a20034814811488106928801942020628030e024e9508c000b820350420822104b28044a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x1046200a0202768e118c0210000c29100215645a08c091822207202190a771205a00c0400cc8005091a022c041524b0c02040cc1d822010021b0020218a40b0028985468042034080119000000ad54014d00016a4c0c08a01e0905a40126900000883000b031062195d0010081b00da403900024388a724810853238100c2302890904051040e11350908a1011011d4881a21062111610980d4209614041f486200228124264003406086c3e0000800e00190042100ac18694a20249c2810990a088185e8021845081af01229841023800029b51185044048204c204c05080a01602c04288910114000874044001045308b0c200014680045183402b4104cd18002810a01a200116869b466822000022220c62080840d020860a0601000845224841129006200296600b0c48d00404240060031680b0009000068e00d1404242406282808801683c412411904506522c51032008304039808000caa0a4c008008f23282c510024103d14001162858910103588060e0480509a08c094094404010d11380c008a3050108819500c08220c802940501006068c40122014600c48a2a48501801590021430804094000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x3429e384a4f591d588a700620a4a41093f54488c615bcd28bed06188b73534b203353d58a60f861300ab031804d634352310908881304ade002410142da028550de6ddc19906414d9c20a090025c334002d04ca0382c3b422f74c676586ec49fb0060b0fcb340a9a0d8b6f852aab13a4829ae8e3bc0e30243cd601716d0eb00a800204c584131099164e57a3853d9680865351af05c91e2a25881b8428094470f3ad92274180995871a1d9004c70021d0000443182e1b4d0760c480e7e53730510172080bb903b8e904d8a6948d54e0816c14088345230700102ca8d18281ca244acc4011440119a91229c0a0c58a9a04007062516088141b4083945894b28d904b8ee84ee808274045063653f3809183705b6c3a0c61100005c200719004dc2c7054c80c17224dae7c711480a10ec08d02a3c49d07ac5653080b4de50e2f539b44c846410d1902000a806b85b4740159e1206381ee38baca092e46aaa50fb68d82ca81669f8683006fc91bb0d3731977a216e1a0e129905a001661d200482821cd9413048c1ddb3d8550a02fa140412003da9064088848462561635900c606a806430b8328d5e56602696567688c305be8a59ed431889157e48c1292823007288d1c4d79290e3ca163713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2665) 1272 3506 84144 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2953Form12

namespace FusedCofactor2953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7075039515) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2953^2) : False := by
  apply PowerfulCofactorCharts.exclude 2953 7075039515 55 [(-2665,1272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2953Form12.verified
end FusedCofactor2953

namespace FusedCofactor2969Form37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7049598277 (-231) 2960 := by
  let classes : List (ℤ × ℤ) := [(23,20), (23,32), (32,17), (32,41), (44,17), (44,41), (47,20), (47,32)]
  refine @PowerfulCofactorCharts.empty_grid 7049598277 3500 84000 (-231) 2960 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-231) 2960 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x8e46c1400004802f8a2a0cbe4372c83a708080a8c6d008055cc10040900080400111000a89cade064000c00000),
      (23,12,8,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,7,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,7,3,0x12dd703303aed3,0x700644d18000014284a888129801f414440094d001109c449100e052230029481a14508210241074201012200151090a0124a50a210ac5226000200890c0222888100880180984720890a0120284e630414003c80242029a084003718002287430c00996009200180181090280d400c8000aa08b0a1298121630404216c24e4028010d86805243040878396c00015314808161100c15e045c2c0100e0401002120609051149e80091091402a0144844800bcd44504830242004010380401a1c103d41804434080946540001b4e0f0810612500b0d8400a013921b421010634240ca4286882a80049801580a04840c00c00248034c80186170a2000476001082ca0252009e00141061390a0240284892710c80c008804088a220184880200032251a8402852924028485540022404021704120420851428094a00622503a044911c8440049480111417c00ca4088a90a1404000c5913007012dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-231) 2960 3500 84000 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2969Form37

namespace FusedCofactor2969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7049598277) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2969^2) : False := by
  apply PowerfulCofactorCharts.exclude 2969 7049598277 55 [(-231,2960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor2969Form37.verified
end FusedCofactor2969

namespace FusedCofactor2993Form17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7011861941 (-2415) 1768 := by
  let classes : List (ℤ × ℤ) := [(4,1), (4,25), (7,28), (7,40), (31,28), (31,40), (40,1), (40,25)]
  refine @PowerfulCofactorCharts.empty_grid 7011861941 3490 83760 (-2415) 1768 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2415) 1768 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0x1180865214a090133192601228391038281d0750041049603c04ea4c0848827022540a05115598015040cf018218aa52030000d782c22cc4430465820924ac07acca0),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x11400213378020183928aa04024034174c2a0862023621d28464184000298008e98280490d0a0409c044602ca1604204524148b8151a4481014100149712402c02e61e002204903042842722210490071a81275028200942832109e000d0830a889046004883033a4120205c05930811181449810d3084038549000820910433d00022b0b00ae00045616015c0410488219ea6108070a920088c0a24c0864040b80b261002441819d20a1061511208c1419084f000624ea05040129108248038d41206085084e401730f00110200292e248058a8d224080a08408a4829170022301650b020921a140813814c00474c143a508c830800150431011b10080480682e980100c1c945500228004266f7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0xd12080290448281261000454518928944a0010541470c30040071014822124084bc0b06c040206008a21c011c0212ca00029600522d00280630270004163804382042408022441364010b40848242c21064489806088b2024148400c1e440262602044080000c86320cc00000047a39460380390800f4084644159881004c30010a142c2208030164350152523000824432a2052a000b810c44108a28c0450025458a850008000bc20019a12a42cc0021e800480050a8d1520051018a2884110840e8002a5022a6112080062525405613406008221a142840061900408cd41131081780084e00e0714e2f10000001982630980000811020323201134180109412026c88300c89130401a1209081684113641122008121020e100e3410007206300a0058250034a00029b4201c401c228803020101b0681a908124220940670010061871405040029148a48c515100043240e09104a00824592dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xa0050a0410820df4500d18540010020c0038c002026040020085830010408800200a282106513698409414001008404611014481945111141ca40000000e9003622000a781e84a15243600a84489f0304cc0024401000201802d6b01431a0946e0a24201426510820420842022001360000c14400002380240180021058a45589414310320420844100100104a0210000241500420401020434000808045109048053138126407308470a00c91a838503048000540e000314a204000402000000002536102800024080440b0240048180048060183c982000d3470a0324a4c027450190094a324828615a1c459b468022500272810088d598c001840000034141244426026000200102c442aa0d1c212032e00090e08ee0827704c82008aef4c40e8a8240240080a280000208a8545406a25e010630992b107202430322409581b6004c2300420210a020020002c2008080d06714321905201a41001100916800008008c0c801009020140d05331e86000402800b200d02808b3868c080ac8000814004280aa0c71b02708c600340001123355b420105a08330935a4091080204600088004403503961be22b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0xe26bc94871e50b18252504600e511a4f6a18c448abf244aced11860b7d14bc1946af2b30134bb2018c0d500c86120444242312b0b1b4280824007b520c60eed9ec2a8501709050439b28260914c82d000b30e902632ef442dc341c3418037e48dd869b6d1b059502cd3f0d65049723555287eb3c240c703dc7160054035c2da3a00689908c821a32040405a6f28717a9cc547893a0f58aca6388a40508760468a990182e449b5cf90038c8026e16382d87418c220000b9b29f9c048c1b82d09dd0104e808a0c2c4a5946c825c7762c110283681072862c54d020038312880233522453814140e51225662008a460e00205951a30a7040b60a0441a2771d209b14d291a982880b90405dc81a0ec18901cfca6ee80002218c170da0e343b20098e00479d6c913a0c04cacb103708501288e129a8d782e48f1519caf470a7b2d01090262c209884c8b002e2da1d6015001471de0718121e6bf0a55562749053587e59a054d06c5b6cb0dd893f600c161c161da117ba63304b8668005a099448320a6ce10504834050aa1bcdbb8338256f0012080a16c686a462121110243098055818c026a964066a7ab14c1e945f6830c45b9a9127ea89118c2b79ac453803105252086853c70949eb23b713e6940a59f23a),
      (67,7,6,3,0x359c281ba27ebc653,0x805a88821ca8403082310000ba01111600821e7c020104408884829044c004a705804010a041100aca804085804c232aa12200883040858410960c164406100213205802040a9824b2a0200495824c601801c103a0c0448a0130a0000a8c821888887001080a43020088d920102430232be00c001280c0f908420a302050a4f00a230018024112210414f3808120081610c1040f2082112ec04420e50104015028206281e0202060c2c9620054016024c0808485800aa320c380c88840014b24246828a50006403c0405b24144236005001008588045908e230580048044aa11188014028840641a0270012102014764b810b12609001202204a1081481087b80060020a403b0020010d9210830018040e92b8200004c182309e80c024c0001f410442918538202400c094a448409057c0894080640494020322910421261404003c0104aa9808c40003a218458b0400960b2c480840106048032004a00a3a500402e1484c48080a040431381008409441018803c20454883b0c0a108400810223412e00511a4100a08806a2041094100c90c44089828c208058474a440020c412802500838305900142030a20128c20041094a3081600604a200c2b4405101085a060418200d988c2818028af04444490018802888c689800030200724b004210018924c02102b0cc204100686010fa88840831048409552570060040800410924413042a1c80a202021214048ac88fa904401010a18202c0406459882a4082003c00a4d50401404a63d7e45d81439ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2415) 1768 3490 83760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2993Form17

namespace FusedCofactor2993Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 7011861941 (-1425) 2632 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,40), (25,4), (25,40), (28,7), (28,31), (40,7), (40,31)]
  refine @PowerfulCofactorCharts.empty_grid 7011861941 3490 83760 (-1425) 2632 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1425) 2632 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x948408704c42804c9583a5040702a410486101d4f90201f4084418c8a1a2101506c1a071228212d288040289842a50096b0008a3280c44080321d1336e05c024484b36430467041c204189998048364d8c098080c818d9360900ccc8e1021c107210613669091201d03b6645c2600a11180a6288006b48052a10c8a01008a5a420824702c1b1540422c2818c110817c0204f95c243090412a0701052e0549900a11d0708109489a1dee164),
      (41,6,7,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,7,3,0x4351b2753df,0x2c48850c003484781040429810826084273048101d4221b80104150a3a002108420e96a8000a2ee021a898420300a2140270127025c8802302b2018c105010a64802042b20ca201e4ca02828066a2a00024492a2002ca3804442c1403206c2941300024c01920a84170c1106088909c3d04262820409a3040061244140d0230a192622048b2050628204283206094854408236000374127046037c400028101414460c4c2a000d124c42832c6606a0001d06d840021098101286500a012a2a52011ad0044112092d50b4020210c22009418e8071600621e8007021218034a821a01072c804077102100c140c110bc60048414e0582180cc05a0104c82203902251a088300a68c12824368604089004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x8050000502020187411901049040800202000200c3004080107000000106800a02081000101e0604914200188100500508b0111d80d0028c5485201000090002c01000810e0024042f9040200a800b149084310009220000400112102104200800081440002240000028821000040420a004008000428880022061892f0040240464a0068c8810044000820008050050484000120800004a86004445d168000014008800404080e0a320298021220046e1082084408288180502000000050789828c0128400400001068180000430112a286241800c08404a810590c08842481800104ba2e904000c0921088184d040a901081800c1230a2a4406000000c0b04000018010a4018a0c8f01000000020500c0aa08110820843b100224200ca0262830081010008801404000b45d11100308900000824000109050050080020800910040898b00293101201007a48c300200088a100008010028210100004208a00000122000114080008021042042440010000224801461084946800a8020104fa1012003800800401a00048020402509518a00580dc440688500500408c00214490303804000408202800b0400000070400810061802000202008810490404c41708020205000050083713e6940a59f23a),
      (67,7,6,3,0x359c281ba27ebc653,0x4064934084a8100000319092e10c0016940258d11810180e4248308408c0d14010024520324447123010a50508420201808960c11882100764016080040821f60a19a90226026209c004101220500101892292030e28028a06451120100886a201a014db004009360c19d840322b2841010380c000300008d100c740600c100180442518040c48400c0808b05920258b0486a000061e03b80401080180244806010638845c10a500044002c45645204008900090020031f921aea02801040c0002810108521082003c16400822121a2202023a1600410480a0142748d02102a2520015a8000910046c36448302081000a545430b84052301404a09445aa41a01440510428445660c62020a40040834a20038849000488860474851521290020500a02308161000600d44a9001901011e04022a028142282a4614a0046502000100128441ec4060920740214204805028514304a2a0b002917500904009d3820068e6d2240408a10061102005790e010d040c602026425e01489940102005c0907d010820891820c0e10820308e686a032800407042005042e0810804825411d8e88080c8a4a018800a2ea04c00a01cc08c46244a6004070b2a140070310008e90024831060908401b00118440720810145d001010030416808613a12420c80390d232002246404201006216284120118006e808444840d030b9405b04020109a5000281044418174cb24010503c0200510884034040086600011412410d88210980439121302491504a63d7e45d81439ac)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1425) 2632 3490 83760 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor2993Form28

namespace FusedCofactor2993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7011861941) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2993^2) : False := by
  apply PowerfulCofactorCharts.exclude 2993 7011861941 55 [(-2415,1768),(-1425,2632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor2993Form17.verified
  · exact FusedCofactor2993Form28.verified
end FusedCofactor2993

namespace FusedCofactor3001Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6999395019 (-2201) 2040 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 6999395019 3486 83664 (-2201) 2040 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2201) 2040 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x61bc0cd44e5220002000a001000204ab98280401518d840409074f21b95419797c51009000a0011c8d80000),
      (23,12,8,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,7,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,7,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,7,3,0x12dd703303aed3,0x2200012440a840c425191093d1015590562a60c01207020500280255d03612414800a00120019131c00800c4510021822f682058a004184100624080003002195088012201051218012b9008527058404060046008861093d00078665490201800041c00088b43040081082441080200ab10b0a8849780497cc403812109980c216052c9508828bd80a216574940085260b0853a20d0888eb2002000240e204040004113c405212058811ef007bc408d02425011e44100010102381200020026b88885822e5086832508014975342280de8a088549a50342180cc84240e0119f4900f4908a86846a802008411208408010616888001c10000c020495330f0005e484308803100301010d07250804ea400c245040224008854c20060000812300410c10028d020b7a20c2004511800801c644c0024002800941243605d5200a005020702401832a3504d54045e4844c5211810a811240002200000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x1c0010115295484e020106621092381650c108a08151935b4024040a406a549c00e01c0608c80a442e006481843028c2320801b5120c20007aa00c8818485515046c052a2010a9182820280a4822bc8040008f071209072082324c201129001285c02859800051200411762012c09b02114101923d25200211e0a8082d7722141a42084c00128a180c16a02078032101447089b3e000d004c8e61050903d21a3054009045029300c04940830080002f498c2a778900c00088f401081260952c48230833a90860a15c0049b202682128f1d1038830000c180a38c10a80090d302640001510a0001c45426043518820401430c960048ce281280011404181582b542481812e0624918084a04006104482accac010c800219d204409008840e461825205018740090911128e1205222440061b50d0040a208280401c88eb0041c16c440049010268b4044081483c6128402a709043d4e010924e00040002c98403911c46d4800a1506b1104112302a0a024c109a400219c513418005184160160384a1223401905984991c0b8005040150f809208060084448383110a08a01830083222088375a42a0224442900000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2201) 2040 3486 83664 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3001Form20

namespace FusedCofactor3001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6999395019) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3001^2) : False := by
  apply PowerfulCofactorCharts.exclude 3001 6999395019 55 [(-2201,2040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3001Form20.verified
end FusedCofactor3001

namespace FusedCofactor3041Form4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6937881658 (-3009) 440 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 6937881658 3472 83328 (-3009) 440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3009) 440 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,8,4,0x5335f,0xe01888f420202c898255120802a02024f0180900849311a058826200010c040c2a8406a82121c000220410c290c0201221e42015000244140400130081085005335e),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x46481c2010bc12402254110801824d423270a00804849106212542420829c9e8a010428427041020886900482090cc0050a8021c8c03101413021224a86050000e5154c04c014412138ec0180484a60009200e20c0001146500030c02c0119a450d022201001005ac02c0152c003810c81828112121d47b6),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x1c0a04008482150204c20120127008020a109130004821040200c238531c106152200c00122072105004921070080080118a049404202a40882d0aa40111f220452030014291108c805c244224201840c8015013040e404d990412401003420030014c340082189404c010598c021119420066c9022600035c0c008ae9202010909c120f80340198c02258080805084c13000104258480213585140010313002c20014098900350085702ea09050838a0840c0a148a2d4100900106980a84093481540488280788004e10290c185088400c29404000110d8115010211c1c0f08230b622060338248002161e306220a4124c0028000531714d511046021454c1248024a200111bd4a050038c0055e0800000000000),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0xc80149100c0aa4100004c640496568340a82882011160392830a44a0008249c82c8240050311a04360304120c02304330c60014034228028a422cb0000d54050061e143001c81134224a81e400a0a10b030868093050282a0b0b9020409481241110958012ed00800c1603116442284804011d805248002c32208041d2a901582560a0048970208184228814c00900702d089107200480c80953002b50c81410442010c2051108810e711000b04619818ec863e01640008030294902012505018208320004b2a4d40000c4012ce1080853021e2020283d7010b00281088511268b8921001842480b527006020860018764814644c282a0b2022119498c008c502600102a8484a2a2800c0028907508844f00016d8010d540861d0802296031101016008f906c061bb11e00002201028b3991401000a8828c484219c0894183026040111f236010014a428038020846266404c1514830024529015200050e029309c01462041506184090322406200e1c4c81400449874208078110006907152e60246400194080a2050208350c13da361a20820003120228308490c857030c998002841422409000ec8aa01a2b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3009) 440 3472 83328 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3041Form4

namespace FusedCofactor3041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6937881658) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3041^2) : False := by
  apply PowerfulCofactorCharts.exclude 3041 6937881658 56 [(-3009,440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3041Form4.verified
end FusedCofactor3041

namespace FusedCofactor3049Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6925740551 (-1001) 2880 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (9,16), (9,28), (17,0), (17,12), (17,16), (17,28), (20,7), (20,15), (20,31), (20,39), (32,7), (32,15), (32,31), (32,39), (33,16), (33,28), (36,7), (36,31), (41,0), (41,12), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 6925740551 3468 83232 (-1001) 2880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1001) 2880 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (2,0), (2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x2020005804000ca5082a8370003822000403093320428e90004288a00202041014088002803085b325101d07242a2293a032c902202007d124294402000c2797001c0120211001a408000284600d40353459c5850498463d21590237060c2012020443876a1644a712410204110d06a3421d532180000000),
      (37,27,7,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,7,3,0x4351b2753df,0x18704104a8008008148309004248100a4600088600282c632d01240086100801026000018d4a080301e000002602060502018208450960d0450b84480895180401481020a57102a1101912888220021404c0e37084800050001560a008484828a0000060014a0130488003b52822a40389108498829001a08200065609890e0184404342d8400900201324880480c422101958100a4c480028c8004e0044042408c040e08a084a01d107008740515235220a27080889b00220000a07196005c02603240104002004684a26328221400828101a80c00202832c8c2200207514d481c00c0c490200d60e1018d540a2090e2046102000022208db86080a034913e00454ae480034803c81238a0187bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x2d6018409004103b88240a80882a38908271048500800021419c301180102012018401864a928930638200a5a808614c2820400159039302410a6a34e018002a01080230b83b0b20218ccd901a35002905000d00da8005840443a2c20258d18698533100a52640d00048891203108480a2440089008d41822042444c000ea0102c286b1148c814000804417872800c2300200280aa20130204148050502068442a00166021288a44dc1901c45a830160aa100042c20702190200b2000132123290904064808410018960408081488484243800082130200c90f80078da81034b49320d8450001ada15a21a8640b462c5e21810609162b0103b0a8d1600a314000088000130d8435100024520890514363c4008e34656110bc5e00d440968c03c088b40453ac80a008520005c99401ce03a1205110d09cb0dc021071901d6071421981920341102500c008c428a00b0911401007209c1040c41ac50e0620000288199820a41a000420180e6603cd482102d0500b1204028020a302858a605592101d0402601860122ce7284045110ec089840848545d309a259e0049412102502005134c02e51c25f0000205800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1001) 2880 3468 83232 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3049Form32

namespace FusedCofactor3049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6925740551) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3049^2) : False := by
  apply PowerfulCofactorCharts.exclude 3049 6925740551 56 [(-1001,2880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3049Form32.verified
end FusedCofactor3049

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table2817 : choices 352 32 [2833,2857,2897,2953,2969,2993,3001,3041,3049] #[3,5,0,3,7,0,3,13,43,3,0,5,3,23,29,3,5,0,3,0,13,3,0,0,3,7,5,3,0,0,3,5] := by unfold choices; decide +kernel
theorem exclude2817to3073 {b k x y : ℕ} (lo : 2817≤k) (hi : k<3073) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table2817 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor2833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7273444313^3*2833^2).trans z)) limit
  · apply FusedCofactor2857.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2857^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7232653745^3*2857^2).trans z)) limit
  · apply FusedCofactor2897.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2897^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7165923557^3*2897^2).trans z)) limit
  · apply FusedCofactor2953.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2953^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7075039516^3*2953^2).trans z)) limit
  · apply FusedCofactor2969.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2969^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7049598278^3*2969^2).trans z)) limit
  · apply FusedCofactor2993.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (2993^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤7011861942^3*2993^2).trans z)) limit
  · apply FusedCofactor3001.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3001^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6999395020^3*3001^2).trans z)) limit
  · apply FusedCofactor3041.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3041^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6937881659^3*3041^2).trans z)) limit
  · apply FusedCofactor3049.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3049^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6925740552^3*3049^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor3089Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6865822352 (-2961) 880 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 6865822352 3454 82896 (-2961) 880 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2961) 880 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,8,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x5443007c452c4c40010850882086840a22080301ce140220098684090c905159104001d4120b0098310801e1930080c4d200a4e0188484900238f1850200d404902e051480cc043121454836212201c3901226d02228054c2212653c0950200024003328500220018324a0b84b80c1005e04010114144a0004b961860942028a7438500d5005204119814050480216c00209004740608201223a100050083152136212600309000034d108cca40a091000081180070d286a0406845008813b148a042048e01910cc2442806909430144100051076490b4212bb1000500118102a900000000000),
      (47,1,7,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x1046200a0202768e118c0210000c29100215645a08c091822207202190a771205a00c0400cc8005091a022c041524b0c02040cc1d822010021b0020218a40b0028985468042034080119000000ad54014d00016a4c0c08a01e0905a40126900000883000b031062195d0010081b00da403900024388a724810853238100c2302890904051040e11350908a1011011d4881a21062111610980d4209614041f486200228124264003406086c3e0000800e00190042100ac18694a20249c2810990a088185e8021845081af01229841023800029b51185044048204c204c05080a01602c04288910114000874044001045308b0c200014680045183402b4104cd18002810a01a200116869b466822000022220c62080840d020860a0601000845224841129006200296600b0c48d00404240060031680b0009000068e00d1404242406282808801683c412411904506522c51032008304039808000caa0a4c008008f23282c510024103d14001162858910103588060e0480509a08c094094404010d11380c008a3050108819500c08220c802940501006068c40122014600c48a2a48501801590021430804094000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2961) 880 3454 82896 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3089Form8

namespace FusedCofactor3089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6865822352) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3089^2) : False := by
  apply PowerfulCofactorCharts.exclude 3089 6865822352 56 [(-2961,880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3089Form8.verified
end FusedCofactor3089

namespace FusedCofactor3121Form39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6818811035 (-79) 3120 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 6818811035 3442 82608 (-79) 3120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-79) 3120 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x80d214c200da320c10502ca0c030842d048824500239229c009402d021900188900c75204248488424002ca0860680941041708c06202880064146200141a0000000),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0x910283026103800695006806b4010010088816144b31006806180014c510000608e0092000ca42403006e39090450064065514e000140c2a489081905011806270802a140066120824012c22081041c84284100a2f27282084854908c1124240200a1c98856483002110548804907a10087024c46de2b848),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,7,3,0x4351b2753df,0x8c741000738840501f92a120212e424c90cab082330083420060481001c20c2924d438263a408204acc6c50060068db40a84050b802400801400b85040024540120c28d806e11200024084506416054c322844080201004d5a14501b20290302a92d840945188066e0100210203602100498000062a2805818b29c021908980000804012005981a4005a2e40d0471288128a4904200808841d7090e248022c38039602310001000c80b850108040082c821002a0010b11e683101320104510040605822da00c4460010280840d111a1b2b4040848d217c488000028e010204901c030400110000104b4222018820100234a4628231e800210004612050a401410040640044010290c00018a0a104800000000000),
      (53,21,7,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-79) 3120 3442 82608 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3121Form39

namespace FusedCofactor3121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6818811035) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3121^2) : False := by
  apply PowerfulCofactorCharts.exclude 3121 6818811035 56 [(-79,3120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3121Form39.verified
end FusedCofactor3121

namespace FusedCofactor3137Form1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6795605439 (-3135) 112 := by
  let classes : List (ℤ × ℤ) := [(7,4), (7,16), (16,1), (16,25), (28,1), (28,25), (31,4), (31,16)]
  refine @PowerfulCofactorCharts.empty_grid 6795605439 3436 82464 (-3135) 112 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3135) 112 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x2a8214110b20114a091a0602a1020844641016004f20160864902910206144823080313838404c4080053cf50c),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x1a00040414c000806c15410b1107000090c02001c5081339142000881010014110280804300500008a4cdb1509382f4c05c944101102414248be1c0010089800e9e46210120001025800018850002cac02b482868e684bc621983b1026a04804301b8708818e52268508102090c560b08e132ae1080000000),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,7,3,0x35883a3ee53,0x24c040b014780412196023420313801880016074812d0008a1e18108028cc00985c018628823910440860c6410600230d8011158404c10028883430510546a8111308200390524e0c210009400543049130004c4ac024024a941014024392d20813001899a024150320c444c42280180948484b1620803010200a73054004f0822d0290810504882a81a0292900b01854200065011da4d00809d1a018c7950100024c000068394a31100d22004a00aa11c9266200652007100822a05009320108a61e00040b9600400489d41c9001a20a544158440a00612201438c06248060d12100000000000),
      (47,1,7,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x1604183624102520a0040d1055530093400502501901704c9003059e842021024018821464884301488000014caea0c0403521202c08884419863104102a0e000786660031c230300040c00e40a92908a20100a2a3841006625105049303e0200034068100194c9a6100401a045a2440a0560444910f000464528092881080425c2045c40ae0211400487024011d880858240014b003896090a1441a2c100830627021210220846504015b01406d401053108220424207230608041a2c1142848348e0069400120d0808dc4012070900144203a811d1021d21008408a480a513100078449110350281122d102c0100432c994c0040b016000203e06490504523300410e2a2804022884a4a8138018100060621c6003330f000382a04104630cc1108881a024256010182ba99400000894061089314208c0120420210bcd060049907404c05205001648065550458100282520412360c103400000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3135) 112 3436 82464 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3137Form1

namespace FusedCofactor3137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6795605439) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3137^2) : False := by
  apply PowerfulCofactorCharts.exclude 3137 6795605439 57 [(-3135,112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3137Form1.verified
end FusedCofactor3137

namespace FusedCofactor3169Form12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6749780888 (-2881) 1320 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (25,8), (25,20), (28,23), (28,47), (40,23), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 6749780888 3424 82176 (-2881) 1320 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2881) 1320 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0x10144c949282198302b040801a4e0069905902a080465007149088201441a740f624881c10233400009622a4880100804808c152130430040119200a31a987020120208753404229d900352838800254018208a0202000908544410c0405a82074040203840220010e3910c038500c0048080b0826de2b848),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0xa1468802240d812c400a002d00108ea4082c103882880121452c2e00002c1c09048c80c184844000792180a42449400f2027204020a46201180c10882a602034a00084225a60d00510812982001942072140a0881460ca2080846648224222a026c400c040a210607a00c0002c050b0651804250191415840024151237144000290401264826209bc001020a00830ba04083208c4380614a41281020074a103400002a002dc51020454621443882206240ea29200202014c0ac00318400490586288b94c0200080a8a02181c9800516028118038c800a5819004480f018500291835883a3ee52),
      (47,1,7,3,0x4351b2753df,0x11ce00082e31121527e02808309324274840b0403310435580081206004470ac9250c10352041025c64c58018028d8c1d0a021502db400a0040090802a240020a121d806c50c100a210240004c5130ca81a0932008040102350136028a169021b49540c0a01d9804628a0406c0408401518000064802394d181a014000006442610819a004802012c09d1680095251481148e2208440401082c401247090ea23101a70070c1d0130008004d0400804202d08005400841132023059e200602008a2085888c016d1060b02101408014080b536162001123e84b120810201c5000880020c03809110b48200002c4008041180405e31051894204862000841808020a0094309408022002482141460000800000000000),
      (53,21,7,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0xc8010a1840204a189145490a0300283462009100a300419005280a0200c808440ca80604121a227018011460d04604a04a202006b100c1c0900a120008b142c488081058a20048207a2d0526004004791906080730100019428329162881900402d078824823208212120314140440120000d1c01a28120030018b40582cc0161891a0080a42089480310014c140c0200108a446310404206810428cd044000044440500d10008b434d5682099a300050200a3400228c1a0000208a6116184048808a00043a022101402c0580851020241026102602870000536a230a0840d780914c2081411030bd004308a510124e14084c87200842015830d2b61f0000400700002484c800680c110a020fa43100114222c21301a84128808ea440d1083181c226a12114202118144848202882490210a6470201d201c800121c45332ba0020103601a044180058188310120b48024d2000000b5260604500f0000015aa8029a03402101a04008c84314816005130aec11008010d80102a49618040819824002848d0116022e240b4018080198c111039010c85320042ac8b41181308c60108000614a08c40140404ed1800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2881) 1320 3424 82176 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3169Form12

namespace FusedCofactor3169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6749780888) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3169^2) : False := by
  apply PowerfulCofactorCharts.exclude 3169 6749780888 57 [(-2881,1320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3169Form12.verified
end FusedCofactor3169

namespace FusedCofactor3209Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6693573291 (-2409) 2120 := by
  let classes : List (ℤ × ℤ) := [(8,23), (8,47), (17,8), (17,20), (41,8), (41,20), (44,23), (44,47)]
  refine @PowerfulCofactorCharts.empty_grid 6693573291 3410 81840 (-2409) 2120 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2409) 2120 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0x128200e601046a0e2742020c0a230020942c105604171018a0105152804406208920a62841900a802831a19e80900820641c81c04c809622108a190c400b511238008600624ac00404d4a4c0103864c005244280a6150b60400161d4418008822e4804a83034071888297000241286340194242600000000),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x4024491a0500164cac1008185b08200748148024e04444001c823dc401e06800200c81925030e840c408924ca009c8008a001a81581108064144c200c08819e22400106738401c0980121925a408350002b2814804200300a82a1a065081048a1c0c0ab4a0018016441262385282062100e812041038e500a2204480111004d8c880004496b0b0840448446c20908456032de00c00422804360820e604012a8a21d500009a1506008711210aa8081092b04d01090241aa041b820c1048144510430b45100d008441c0d1c1001410710288906301008c2c321048a030807480122b080000000000),
      (47,1,7,3,0x4351b2753df,0xc002381814c850a0008c2d64244d10090980312846288a00000a4a00b19004309071a1020f368002820a0721246211e0c088c04c0022000022c4b240500a4004a1800a90a700c14800c2941020040057251601040a250448824c0a170480314084a892117c0058284041019000740500060628082280482e18024b2618001108220021d000509481620a80446842022a2b41100330c800805135819036000c8a8218808a100300c8c082020980180864003402120328408e90582044080401140e302721308240904800801c0c611770080019448850171460010a89410880041116060410200034021624208224800628a010420c768001100256224494816002020001150140e080000c8171887bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2409) 2120 3410 81840 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3209Form20

namespace FusedCofactor3209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6693573291) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3209^2) : False := by
  apply PowerfulCofactorCharts.exclude 3209 6693573291 57 [(-2409,2120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3209Form20.verified
end FusedCofactor3209

namespace FusedCofactor3217Form9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6682471684 (-3055) 1008 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (7,0), (7,20), (7,32), (7,36), (12,17), (12,41), (15,20), (15,32), (16,9), (16,17), (16,33), (16,41), (28,9), (28,17), (28,33), (28,41), (31,0), (31,20), (31,32), (31,36), (39,20), (39,32)]
  refine @PowerfulCofactorCharts.empty_grid 6682471684 3408 81792 (-3055) 1008 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3055) 1008 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0xa4c2042b0f289c40400008c6480000),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
      (47,1,7,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0xc8010a1840204a189145490a0300283462009100a300419005280a0200c808440ca80604121a227018011460d04604a04a202006b100c1c0900a120008b142c488081058a20048207a2d0526004004791906080730100019428329162881900402d078824823208212120314140440120000d1c01a28120030018b40582cc0161891a0080a42089480310014c140c0200108a446310404206810428cd044000044440500d10008b434d5682099a300050200a3400228c1a0000208a6116184048808a00043a022101402c0580851020241026102602870000536a230a0840d780914c2081411030bd004308a510124e14084c87200842015830d2b61f0000400700002484c800680c110a020fa43100114222c21301a84128808ea440d1083181c226a12114202118144848202882490210a6470201d201c800121c45332ba0020103601a044180058188310120b48024d2000000b5260604500f0000015aa8029a03402101a04008c84314816005130aec11008010d80102a49618040819824002848d0116022e240b4018080198c111039010c85320042ac8b41181308c60108000614a08c40140404ed1800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x143020541030a834005000402c0820040100250c28a800018b210002c34a02a900004a81202820299400008800018910830010500602200d484200000a9000208508a288e0000002180d0200a00021090c01880412030902025301022c830200608440403064100240d2a2880000c22828000b8220808a20a06400b250040000440a602888800008584a0001c0680102848408210214140020044013162010160c08802644010006102218024220000684820884080801a0705030240028788002401600004000a18a21420880a01900282044800c188040001500c0a002489040100222200401048920028180540001008c180091020a004c028088214228c280010000340120008f0a001206050702c0080810882090b0000221200c2204300040113200881834040234640110020014142042081090a0400b01c000290d080000888a03281100001005268013028228808220e8000a0a21800008a2a58120041306010110830020609a20406520204860241008c018484200028020580c2000000388a28850820004a80000210958022030050400608448c00008800014ca020a0240a900004aa02961a0004268c0000a8a185200401002081a01000500160a860415020614000000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0x184c000202da441100014084481b5282942005206c08b00943231404434417804000c00819e808e6002201858008b112080490894c911d930000022080442c614b42840051294028060431428d41420312a008001a8849021043092060b402060cc0ab0121904dcc0e800a000101130404890414a280809a01b3208504004813084145cc0800005410046a060302c008cc18012ec0823008921a018220088520110c800cec80f400035450080081319090020d03c02453800154001bc224208010600041104285219288420a1383111c000026054100002561a2400022e9401838a82844904814490108b8d2200c580410c0c00005752c10012828a00280d0094168e8824c10286050868c40452980029001b10088988400a840e2094a1001004814382a612680082b014603009014502006704800c28c180018c090274680498089221430120858186015850500008740014151c9001058428804628004e325408700068889146828619218700014c220a400924902c064520ac068161928028024000409100199c246628450110b842404842203906410b1000b12c1c054302200840164098122886204ad9801880001049f81d01010414112c24a2c88000281380138864860000851825202060861200168318040c5d05000e0a80940a4781150402904a001140121000bb21426c01402000c90895083c5220c1102880c010e220160005033806309804883328a004120d04448054019000602002021cb28d066310400c0742830359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0x862c81124020820808208401604704204120102000a8084e020ca00480e80481200006000a900041024649023240021082e0002050b82088358c2d80020504c200092400054440810180921051020001c0080024c4b08212516296206c42104018024072e1000000608390609d0890e02090299a06d422ca04040450084a01001203028042093081050040889d8014640902ba04120309200c009808142022028042006005008e0020829582280600209014319068da20908010e39091604c11c04044c15c4482728428001c000041000150e54c040000666014040c06025c12a1402417180440950400700807002066963440814591008228840000205d081101100824012c402212a68a80b18101403128018840049052060211182e04540107c1281d14222a3101c108246950a0509100844916025a041240088520001010388c641000028040e0004488010242a0392929a031001c8c0020224004a0441134041651840136182a1226128a3120521c1201008c00446b02041040a01087c05c1a84109146041002c002020c0a0121ad221195230100208256182a7a830808001500088802a1888020010840a1c8300c25a0010880008003c176e32001108014461409c000619508b84e41830202086703140a5801a900061110a9000199b100a81444141880420149c49b48590102801c4000082a4092040060448e8902000812449de48003903040100832908004206109750020043a40501a9a4449440cc4002c5832b038000a55401a990608009c2401a00021042b20610129e8051210101c00efc00923117180c00e811003e1141d101b8048424460d1220e007034208506594c111204c083180cb7ee9b8d68e94e26880)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3055) 1008 3408 81792 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3217Form9

namespace FusedCofactor3217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6682471684) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3217^2) : False := by
  apply PowerfulCofactorCharts.exclude 3217 6682471684 57 [(-3055,1008)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3217Form9.verified
end FusedCofactor3217

namespace FusedCofactor3257Form11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6627646384 (-3015) 1232 := by
  let classes : List (ℤ × ℤ) := [(0,17), (0,41), (12,17), (12,41), (15,20), (15,32), (23,0), (23,20), (23,32), (23,36), (32,9), (32,17), (32,33), (32,41), (39,20), (39,32), (44,9), (44,17), (44,33), (44,41), (47,0), (47,20), (47,32), (47,36)]
  refine @PowerfulCofactorCharts.empty_grid 6627646384 3394 81456 (-3015) 1232 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3015) 1232 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,7,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0xc0414308c8d8490082860101c066022083740280c223a102030600046d284430c300c208848851a200504110b8824081c10014612cb82014207d45ca9442000084868138a04494060a6281a050881b0c9be0c003101302045884b84802128a4840901104441c00a3114508021322aa400d0201520294398288210a10c80aa4900ea405c403094051501021a04245231004500029d20040960081c01b20000411d8413c521200918808301c04400b006d4004d8848810000813d1408d1ac814082330081d000b0b6200124b04800b0498058206601286a2918290803c4990442004900000000000),
      (47,1,7,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x10180c107904890c0544295809400010108812a4d00ad164cc2043180062160800143894b84451086194004012b91411000810b54c0000818509485914008051862b0600413006249104038001540a09030485048060256a429800c0001016e8020a0822224802500814588a268491408905508364112007706284484244006405190182061b0430000481a6b24201257620041a88a09e0108345052201b00235a8088b100810f00020a4403c041098003042580351d20200f1005350608000f93130030e2c009181a101138270a0242592118a0c0885c880400464015062480400c6084802146130060c0020008a9e200025040d01100a07400480020c9a2318041b1506120e70100471390020800dc0020320140b0820810201612092080a4124c028c0043040002c880a11a1275008c00420e01462048220802214b000200151c2a080c32980310185444701208038009d85a0500601011230a472830a0070140700a8822480f9026241008081158a000a401414b07903212a9326020000038884042382098c04a0802948852011044012319000a0004900420d2168812094820520ab4011180003070b8000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x1d202084d8302024009c0000020110056410a8482428111c750408413082081095492122434100000042052400104001000000264008020002014004441514688c0405014210910000000800944009800006000025240c490e100284a01c038254d8010a2b40090a0c0b40050303430305505034448034451c2400004400001880181800100000860100000555a2a8108680b2870801c21c046012010000100080831a440001bc68100880000100482000101081021800160498302814181808042000400201115454810441c8222402000000010034000029002404200001800201001804100c00402000c000021012004a000016004000000020122209c11040951544402001000210080c0c140a060c9034000c204084040002090040000088040b1ec000112c608080040000402403101c21c00870a680b0840aa2d55000004030800004000c0c008c0000110000121c511600911605055060616060500168182848016a28400d9520e01c0290a00438491812520000300000c801148008000000448421405010188b1454111001402000200801320000004001040012502100000041612242495484082086410810571c440a12090a84135004402000001c801202060d9082025c000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3015) 1232 3394 81456 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3257Form11

namespace FusedCofactor3257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6627646384) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3257^2) : False := by
  apply PowerfulCofactorCharts.exclude 3257 6627646384 58 [(-3015,1232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3257Form11.verified
end FusedCofactor3257

namespace FusedCofactor3281Form16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6595286724 (-2769) 1760 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 6595286724 3384 81216 (-2769) 1760 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2769) 1760 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0xc140890007021901600a9600200b5868111008023348a0018601600228ca10071060094c00127600c02428824270aa602600a0001ca091254302028260410e46019800a1500241048604110d214213820bd140208210414e40c424a8440242488464e140400c126a044a8220085e09208c90384121d47b6),
      (37,27,7,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,7,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,7,3,0x35883a3ee53,0x109160c024880638500890c00a044350554a08b0012505722400404d3a04000f04a21009920140a882011c2094c008cc92710aa00a40089601118a4382c000064a0010153c6300b172020164b71014c000854301a0129280b02a822014102128168821e4005419ca00810182208d1a424212030028846c446098150480b323001902096938480101052a4804806a4640019124185400520010860e4941380082191902ac541140858222801064043511003618800c104ce0c204411388228c3007412006628021430f0a200161025c0d00033003918085880d30904038501a04064880000000000),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,7,3,0x12dd703303aed3,0x30400880c750d828d4a00050400d808498048202202460118261a0900009442b5008080554608c6808103a8d900a6c08082484810400020881e598d1500264983014b403ac130008471084424c01800c028b05c10403d64210000488823c85300c100846092609902206c224c46200a2120e0111404610024e0010489a02030324216000869040028510500021a1080a870700440e00a00883010621182a0ec0acf044000c1016a860044208082110030ab400180011079a81b82a0c423040618802803811007070a80842c200050450a00104b0800342126060202c890400392004310144403820228023119221b02204c832483108041806509e28889000042135a01041d068a01a00c019211084610800641ae01694060c932005458cd3c08820003040909208081a2804d8ae04080b188315500808456a1148000480c320c40312023020900c9080d801050002958a098571808801062d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x40028050000c092408048014827b001040004098200000010102a0c0000820000840000144301888460124a2606262076308103004804204236b02b00480002108004040920936230c0610338006482d00a500090200001041100040010250020080400001070400002020040808410010001810100008110000800a53dc253004291808b12203220280002480002101040000242080200000de09807e008400000a080500202011110006232279b08642800308760802801005020040001a80007b41118c0000050302000500209144023c884c840e24607481040a9122911380162014023400e444a244a81040970312381099089e20114482005000206050000018c4416f0000ac00010020500400a00837086000a13086cf226230004444020200500828000010803f00c83d80000200821200001040420000920000a022602246880c4a1006521de52800800044080004040c000400410808100202000010704000010080200520400100044104000020480052805a093000e604301862364824810100084200009006a06b6210210090060408637023230322924031088c061140000108000208000182a040400000020c81000104006f2094009008124818000500a001000000000000000000),
      (67,7,6,3,0x359c281ba27ebc653,0xc02153841115a0101a2220174000231041022080403e7841008394800c882504845535008820508020192155310c80684080690821a1020c110048132100218089a0c04054d24195020401a0e006018c906a4800050c8051220305c0003844446104c5400049b110040c25010a000c01f531030902040c5042109f03014900600311403c942848101cf28208448810413c0820c21a04002080a7042203748810101e051810502a006802a0046934306131540068484040c924d28002111301c300f0098002945058900a006c422824da02311c4268804684020118885522012001a039016098084500a01081d26e280408480214811012002419234006001de10812810126c200100370094041d4970201800c1080c05e431060c8000189422082f80003244894a40c0090107282601029103ea090212108225130100a48195520803c002028634688611700008c40802101234d069002171401480130048180101232128740200aa4084020723080814112a2043c011808211020400842140c37050082588a007482c4c020a42081158045a010431419102230805208c1000894b880428009a0c1c100a4a4208010c5201143030045206006810c5081816842022808b514018143119b00418500460024888883d4e0040c000191631100c92460021080349616008204330d40848482304084457c200010200600ea4aa9004e1508320892420813512028484040450106142020088257c410254119a260203400a0082ac9400f001359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0xf0c8000127006883065f80504a202002810825b080ac4226c0001611574000132010c4208842500298495840c806134f284000445080255082608e0115a01483831115902808021219c161229004204620e048308cb108002a00009081ca10ebe000480014010d185d846304c180409491c88100202e111180c8a61408806106841509080f89b0c007600521010228629800288828185a03248141580314090844000898606a4505542c22d4803040050270000442c4515c31242c2200802a63aa40010102a00ec0108037628038c0a008a9b0080b2800081c1822a80ca4258830d0a960201080825018807205350810a0042824760b0189068830200c411d0c084840c880348120146ad01140c80d8101156040414d82508000951608192082db2104201a246034066140a008a099a45890802602240ca0050690c801308124c8e15800340282804a101a220808c049c884094b00c03c08217012845804045990420b0088b0fc0004184981088088a812908658128418022300922710365a06a62208400004c002a47000a00488b3c001802444028ade5201c380855100284078602225e2d0006400229028504200c40c3705a4420222204029720800a28004c588311782249b40420500d1204ac288514052c402020ac204198289c0600082308624421908601c0ace00229004e024918215095042401043441c40c0ad802c002058988006061903d008c86010825040c80a2720d808a4180002b05739a001811080d8ca00149412242042285086902010011071c8849aa81121828402251c08a2c201c10c024004f0814416096642080c2e049814220510203608012512241a61a8022041434e10134249007ee9b8d68e94e26880)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2769) 1760 3384 81216 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3281Form16

namespace FusedCofactor3281Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6595286724 (-81) 3280 := by
  let classes : List (ℤ × ℤ) := [(0,7), (0,31), (1,0), (1,12), (1,16), (1,28), (4,7), (4,15), (4,31), (4,39), (9,16), (9,28), (16,7), (16,15), (16,31), (16,39), (25,0), (25,12), (25,16), (25,28), (33,16), (33,28), (36,7), (36,31)]
  refine @PowerfulCofactorCharts.empty_grid 6595286724 3384 81216 (-81) 3280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-81) 3280 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x741705cef3a0a82e6b9d0741705ceb3a0a82e7b9d0741705ce93a0b82e739d0741725ce8),
      (19,2,8,4,0x30af3,0x4442a60810390406920200f2422160184940302ac023012458200ca80740220a442050c28c08981204b0230af2),
      (23,12,8,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x5a07105c031a8100102041000442c81000109d8764810088810c416515021a441790000081021185012000c86713700000a62281c332829a504498001040e400c6c078c0164242088983532c262840b0c4a6402806cc075a20145290005c0800c29001020a804228102c0010e5864204600140924300686852e4008210f180b4510150502e3c061001100291100509204080101131004020018551018000901412031309b0590089000490c00606802100904400803815860b2a00a289548dc40090300082890291ab14c020020108046500c80229076d295002e71002001c8104135883a3ee52),
      (47,1,7,3,0x4351b2753df,0x102b63c50448108844d1c25550149382a984980e8421898c012503802c071022330e10d437d2900060a4340a074e039c3884d810542a0010639000c880480c60037812a04842d8490a80090415005155b04630802095908051a8d3a0046a0114724353091f005c04898542a080b04041e46a080010024411b8492c310684a00104291010614b0011d6009066ca00267a31940481061804c4089660139f10209a280190b138a08906020a048e080240049a12220001d030144485b2744723002001224038992952490010c051264115d2020b1588506c11a15d032844c004800c54021100071541014c400420201401234a41830832947c004004b8140d10014c01846200380820918c18922810014800000000000),
      (53,21,7,3,0x12dd703303aed3,0x50dba0491400490182126c1100c62202290901301b183000a13034020484c831221808820c48808117208c816952802a12200018230c0e014114c18048230412d0481444a0046402da0068801291a04e01140301102e0081d818050703820600224841100008d38e100a80154e8210001d8400162d4055101504405010a84a254210108501410014b481851418012182d2021000c2c080944238c024129a0c0008340278486025a00250052002d203090b20160800182ca412018e21148181a180042025a0c2400c1450c096940041405084042152290a84050110540455015a340010dc000020b95400a80438e5880004410922003020e070580c0dc0803a04006014403902c6a4008b002da003100291140905a410620900c19441403818620c2002242a00a54a409882744080891820880c22464990902016064080060c6c0640584a20223180441b2420c04900104902ed8500002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x128444880a84b1d822088982018380a20a1118382444200c0209203e1500414003a071320334130058890a4b80d00d04314002059147308004b2306480a0a8189100111ac150a00256c4711380432680104000e492100e5584121ca804290c78250204405a2c89012400446d070401ae227004028208a0401615b0c00048894090e29111a12005c3014094830c4e042201204409730800261006a66a824410c0040242031248c0e903024855a835030425100029028e62400d26185004082315840c854470000a11500004c819612002a10638a0302000182381171e29082c809b2400750a0c212b9821882469520c9021005e2200060123dca8e325e8000201820524060192814410005418b0978121410ce264016000f9b221c450109803c080ad06030a29200642084b050899d68202a0f10800949789301051081b2069008dd10402914000334280742900129100864980209c12091c1e21004027a8824a0280828312a1008a9006c41515424302a600abc000860905b00209886281863024c00e844a02220c0700e007254ac04a0404805b59315020a210614d23892108cc10080a42552951010007800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x8050000502020187411901049040800202000200c3004080107000000106800a02081000101e0604914200188100500508b0111d80d0028c5485201000090002c01000810e0024042f9040200a800b149084310009220000400112102104200800081440002240000028821000040420a004008000428880022061892f0040240464a0068c8810044000820008050050484000120800004a86004445d168000014008800404080e0a320298021220046e1082084408288180502000000050789828c0128400400001068180000430112a286241800c08404a810590c08842481800104ba2e904000c0921088184d040a901081800c1230a2a4406000000c0b04000018010a4018a0c8f01000000020500c0aa08110820843b100224200ca0262830081010008801404000b45d11100308900000824000109050050080020800910040898b00293101201007a48c300200088a100008010028210100004208a00000122000114080008021042042440010000224801461084946800a8020104fa1012003800800401a00048020402509518a00580dc440688500500408c00214490303804000408202800b0400000070400810061802000202008810490404c41708020205000050083713e6940a59f23a)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-81) 3280 3384 81216 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3281Form40

namespace FusedCofactor3281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6595286724) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3281^2) : False := by
  apply PowerfulCofactorCharts.exclude 3281 6595286724 58 [(-2769,1760),(-81,3280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor3281Form16.verified
  · exact FusedCofactor3281Form40.verified
end FusedCofactor3281

namespace FusedCofactor3313Form8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6552749166 (-3185) 912 := by
  let classes : List (ℤ × ℤ) := [(17,16), (17,28), (20,7), (20,31), (32,7), (32,31), (41,16), (41,28)]
  refine @PowerfulCofactorCharts.empty_grid 6552749166 3374 80976 (-3185) 912 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3185) 912 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x1099570858ac1611840810481ca44d0adc38440c090086041d881350978c43241434734595805680c428000204b00110809003001d3c8e0008044284917c208088122980b9288a849c17011499b62180280022050104080800a22840010e284099d218040008838000d82a8216a6000403400080800000000),
      (37,27,7,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x80451471082040286c8a009089141282a50086c4008401136e0011426409020c6009034a024106424c18404811822055000487424520101b2011b00e0708108600c0c34810182004aa45504432220248854144181601e0142014822031024642140b5080740004d044c028816da0210009188a40002e582612080222d8148221002723000c1801ca546040004210f003825d04824060020904088278020d008b8c02905840318e00d42008156101000a9a0888230a850084000312ce00f021e82009048c2106220890068e20044880928a44842820428d0190302a060d6602028084a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
      (53,21,7,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x801101022702a000504027655964c26008020870050201c2024204c41006c8886a0008000104844778340f084022800084491144a46204341e24c80804c0105002268ca203c861d4920080c440eac196320940312444080203acd820511503101184819a124c3700ec3442002002086000003d10c40000380a04802310b10248f6f000c481218201852080800019011089084905008040850863000002ca0410413851d6069040012bc4d222a0548f80888064280d4000823528000202080d00000202802072ac18600024012421401811401c5400094f7038842e00092f2806920d2108a8560d210234c6502068053634656205c693818500345049014080130602800a85060022029c281a30b4028c8b82314089a95540041d608262e41e000750298fc40d058a081c1000260002011991b06452e09282485ab0463840e162c402211ec2202024c24200904488062600000751d03a90063801a6000d8014920800445004048414501103b482281b885010600242970008a48d110729142508402204002a50c091258b413c8c0252c20a30a3320a24c268100631ea24010889012a080c1242a000adee09822b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3185) 912 3374 80976 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3313Form8

namespace FusedCofactor3313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6552749166) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3313^2) : False := by
  apply PowerfulCofactorCharts.exclude 3313 6552749166 58 [(-3185,912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3313Form8.verified
end FusedCofactor3313

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table3073 : choices 384 32 [3089,3121,3137,3169,3209,3217,3257,3281,3313] #[7,3,0,19,3,11,0,3,0,5,3,29,0,3,5,31,3,0,0,3,53,7,3,0,5,3,0,11,3,5,0,3] := by unfold choices; decide +kernel
theorem exclude3073to3329 {b k x y : ℕ} (lo : 3073≤k) (hi : k<3329) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table3073 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor3089.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3089^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6865822353^3*3089^2).trans z)) limit
  · apply FusedCofactor3121.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3121^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6818811036^3*3121^2).trans z)) limit
  · apply FusedCofactor3137.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3137^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6795605440^3*3137^2).trans z)) limit
  · apply FusedCofactor3169.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3169^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6749780889^3*3169^2).trans z)) limit
  · apply FusedCofactor3209.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3209^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6693573292^3*3209^2).trans z)) limit
  · apply FusedCofactor3217.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3217^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6682471685^3*3217^2).trans z)) limit
  · apply FusedCofactor3257.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3257^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6627646385^3*3257^2).trans z)) limit
  · apply FusedCofactor3281.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3281^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6595286725^3*3281^2).trans z)) limit
  · apply FusedCofactor3313.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3313^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6552749167^3*3313^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor3329Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6531736219 (-2079) 2600 := by
  let classes : List (ℤ × ℤ) := [(8,9), (8,17), (8,33), (8,41), (15,8), (15,44), (20,9), (20,17), (20,33), (20,41), (23,8), (23,12), (23,24), (23,44), (24,17), (24,41), (36,17), (36,41), (39,8), (39,44), (47,8), (47,12), (47,24), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 6531736219 3368 80832 (-2079) 2600 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2079) 2600 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (2,0), (2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x1422220419209c012580f0042110921806300a4035412031041a2054c0402e0894130a0440c504819103484f50c),
      (23,12,8,4,0x5335f,0xe21c08fc04242489a05d520002a07024b2180101889350e058a222000908041d228604ae2101c000a00411c2c8c0201024f422140002540404201200c10840800000),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,7,3,0x165e211e9b,0x1810028233d09430bc2801220034000a54122cacd2cc4040bae59122400480234206f768480a2100341800863200840030348404140a20b8a4c2c986c88bf81120fc23186c01210380825c18c71c8c544942ab6aa14915189c718c1d0080e042411b0c621f82440fe889b0c9a1928c822814101096060010802630800c16004228290b77b020620090012a44d3ae810119a59a9824152800160022400a9e861485e220a0040c365e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,7,3,0x4351b2753df,0x410a0a30000612810044004c040105004a14090c400108202f18828c4a1880100823008885a4100001100041807012408100e2800402247d0962420405a9b0b10160420281002c44600b688300c04011441089901182cf10a1000a8010826820040210143a02600100091880d380386880248e121d50422020084164a2902291c41604e8b4004a033400900402000032213084729a303402828c000032401080d8081080300ecc0231452043692a81812809b01450b464010080204628986540d0481442048000990ec03628608005448004143a005002004843a14042a05b62c00c0146c66a408204b8c83856492860830010240c008d820198821aa6126484e908090a93f01404239c00105c62000000000000),
      (53,21,7,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x8008f0d044082041046171a4a2000134a001a080222440c03088c820408408800e182442340c28278009440028000004eb023468016c8401480c88000100b94620a0064078841215420828025608551180c4842100350120182892c081325013280d9620044200202050134202b001240104ca041180268260818400c090c4434b50008236000080451121245680034400201482408202022534100d180071100441940901014232c85783800200910c802d0400650e000b04a000051e000c0a120021049828200040345426064002998004802682269005584700028510d160204414906918908822c060014630c2c6005800ea0028285828421086010263814004146408406020451b060222640840a022651200831540c077220187002002420a8bd005a000881080a0220aca191983c20600020869451822004526021006801a78482280800288ec20103000c280d800950420660940011e0008110285605840802060c00b00ea403204400732a4403400814829090200a51a0280d814808084411c108a202058203c48628510058188308b0201069908b01808c0954840202042282cc8800009729222b62183e7b92ba),
      (61,14,6,3,0x1713e6940a59f23b,0x1180c8285a2c7254158fc90b071c66119117240a275431163b05600b0b1245130b015f014261c4079417323692d66633673c8194548398862c17f0005f53538510143505d016b4b34e8d5a0126360b2f966480e1038fc00d22951215b5bd0043512040a8baf0222a60188a51030ab5b220d9020407c1b0ce414700688d9a7f00cd1c16289607bb15172068cd38c2dc20421db006204492b2c8de15a58d50984a420e1a6c64184a2561b83ca9c1520c399681202396dfe1051524f230b584100630a28b1d33f91710f04110fb840505ca06ca916c98d4a02322ad7c455d81178e86994446ab6ab1114cb0b8f440dd511f5aa26202958c9b44a9b029d05010ef84410784744fe65c68a286300410d6862792545043fdb4e20240b4ce182541ca9e0ec352290c131b2c3821290c8558d2d43d89a6a491023006dc21021da18e598b0274546ef0348a341c59807f2cd88b0071413986c1f010204d8226d6a86045288c032a2207ae8a81024561005ed6d42454a25801f8e043809334fa683632402d58b96696b405d056140450e5657d0007f41a308ce09514c09e73663335a4b6267414f011c321407d4068645124686803506e3446157228127444c4331c706849f8d415271a2d0a0980c4000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2079) 2600 3368 80832 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3329Form25

namespace FusedCofactor3329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6531736219) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3329^2) : False := by
  apply PowerfulCofactorCharts.exclude 3329 6531736219 58 [(-2079,2600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3329Form25.verified
end FusedCofactor3329

namespace FusedCofactor3361Form15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6490211148 (-2911) 1680 := by
  let classes : List (ℤ × ℤ) := [(7,20), (7,32), (16,17), (16,41), (28,17), (28,41), (31,20), (31,32)]
  refine @PowerfulCofactorCharts.empty_grid 6490211148 3358 80592 (-2911) 1680 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2911) 1680 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
      (23,12,8,4,0x5335f,0xa0d0028c4044003280c40420b84501282504303480058424422a4084c4806332003001681138012811c911048a02168241806102816546418261006d01a42800000),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,7,3,0x165e211e9b,0x2c20f0b0a4201d6a40082c6d282b318406529d6308200286258a0900439a20e28161101c98a0a904aaaaa820aa38194c05b412918d021a80990e04b0951e00a80324144803ace0075a00b10509910282c4c4180c1191a0a044c85046802d70039ae0091412600a803c548690384c80ac2058c4a416d0194c0e2a820aaaaa904a828c9c044340a3822ce1004828d230a00208635ca53010c66a0a5b1a08012b5c02128687821a0000000000),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x1c561890108c21d01194216c001f401c18d0a48953008b2003514808401000a801f538a21d208210e982c410606393f4820480091c200025190110044680c4200100aa88c6e024007000a051240601d12e208880830109044a045a12a1820300e529181d7510402480b81a200314080884a080008480c4081932c54028181214401208021410c021280a6e444203022a07864c1022001d80852490e070049c90823e020160188402a0a00040c020c00d28902000111210c62210b146341020401600822580a054b92100840064811719210032a48c40b248c24281cc0420006840010400544040106408604080491020a0a0d29228488e0000088120e08204c80940100284e00010818c00c02804000000000000),
      (53,21,7,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x8089800a08022618c40218083551282000023062133041ca0002412201020d0028604a08007610f504405020c0b20003434100003120691020de060200c406c024242415a0043849222e3505058010e82144200324422840120135028100be24227026a002228d808e1002e500002852040011142140825000008801b2a4879c480230202a006201a0329000044102000d185045000060d828004801a0481001c0680c101d05780c105024199c938080168828a00110c084013300420044058002201802613024542400014514010800010054260a8980c0423047b0a0e6d0c8095840401a242223984810a2480bb9c1002041eb00906a30416808414200884812120468c4038020004518019a81314054114c3889122482980808659300b859285640021412d20218160800428a0602e10e0c90904b045aa2c10940213382811016908860000020436c023900080a06280854011954230053521610043008c108400440800996004a222845920100b6282000084c3502185a83a2a600021820682820080a402aa46030204920728d2062223814851200030a018a793a0a080d0404800ca02448145f01029800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2911) 1680 3358 80592 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3361Form15

namespace FusedCofactor3361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6490211148) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3361^2) : False := by
  apply PowerfulCofactorCharts.exclude 3361 6490211148 58 [(-2911,1680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3361Form15.verified
end FusedCofactor3361

namespace FusedCofactor3433Form27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6399145212 (-1975) 2808 := by
  let classes : List (ℤ × ℤ) := [(4,9), (4,17), (4,33), (4,41), (7,8), (7,12), (7,24), (7,44), (15,8), (15,44), (24,17), (24,41), (31,8), (31,12), (31,24), (31,44), (36,17), (36,41), (39,8), (39,44), (40,9), (40,17), (40,33), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 6399145212 3334 80016 (-1975) 2808 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1975) 2808 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x888210384300a8446000288489023a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x16271400a001200147d3d30553b09e5c1304041631540402033ab408001000a0008000884e456607b4c00000000),
      (23,12,8,4,0x5335f,0x10008e1202a0109210326000802ca0300c114098405041501c0426822000e84402d0082411121b0080286120811883802290009519102461640081150a0085c05335e),
      (29,26,7,4,0x13d122f3,0x404401a128871947060159006a020010d0282920420408036000a351a4802068437891101348838860206ec08825049840971474810c90520881bb020308e0896404448f610b020092c562800360081021024a0a058400202b004d4030714c708a42c0110100000000),
      (31,11,7,4,0x121d47b7,0x50266a521b220c9020009186016d2488455915002480a0184cd6023c820934007e21c8e09099942080a0000026104200182829ca1052011082020570c28c408800520200bd722914ae0074a0e1848c200010260040009114000a00800d60f01620a402200080005604c158c60801000e200301026de2b848),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0xa0589224020020d4c9a00e00410da18181c9004a049c413800222400581e008e40a4981300524408c085c30013900532206a05600144322826010811e60440c0221ce608002261200640e0000ac1025a410804a0535058541500c02144820429880052d503031192089a00608460414a18702081205c922044500a64c6c80222010d6922000118884880843c06a210904310800c01ed2704106c201611455200818a8590000aa4212238401a0d490810155609024202c883041d82043082288a048100b008a2d4020e2c0e08111408e0829d0c402031810c0512084c03512004b8080000000000),
      (47,1,7,3,0x4351b2753df,0x10181812e8051822b60014883980001a1452140048c653418c80220203005e34088088211809344e800291a0882984009611210d0634052400284002030600a0680315425300241aa00b8010009096a204105320424660000244321e408408cb902d0020200c13c810b00810c0048e1051002310c10193885a20020000422050a3409220048041608878111120da00c054011b2a14444800040890e0505a802410841944c8444318048020f0e00100410504500422a00ae1810250c008202c012089268d04543000250201100826c2000d023854a300e0123300048212a5080000170cb0800918128008405040094c0500b43054042114004b2001c9000088032068c00d0280240640861040c008a7bcae4d8ac20),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1975) 2808 3334 80016 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3433Form27

namespace FusedCofactor3433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6399145212) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3433^2) : False := by
  apply PowerfulCofactorCharts.exclude 3433 6399145212 59 [(-1975,2808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3433Form27.verified
end FusedCofactor3433

namespace FusedCofactor3449Form40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6379339346 (-249) 3440 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 6379339346 3328 79872 (-249) 3440 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-249) 3440 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x1254105433c39140800240063404000),
      (13,3,9,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x81a409032206286140844a08805c02a60083449018806a8180524300d08849e008092c041381020ca84444f50c),
      (23,12,8,4,0x5335f,0x842800260120a020a00048f21008402446148604408210e0000d504261542021808131000340b104249883012010127810054012a8900591307a1011c031105335e),
      (29,26,7,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,7,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,7,3,0x165e211e9b,0x2830f280b1201d2248280869283d118c1612bc2b00240202358a8100421ca0e2c120520c9828a90426baa8262a108d4404b4961485023aa09c0e0c80919a0098033400082388e103da0270040991888240c4194c11812088c4c81007002de04389e2080016600c802cc48098381c80ae2050943496901158842a320aaeb2104a8a2c98250240a3829c210840a8d6202012006a1ca43418c45e0a4b080a89225c024280a7860a365e211e9a),
      (41,6,7,3,0x1b382b50737,0xc21052f400962b88400401801c0ac8304d011158004b50e020a8007228205248048064a1c0849ce0000c448155482a0413446225c900080912200205498c5283003001041a082614004e110148fc2a10041028208c8412009c8c8c3008304171040399080e0252038084ce010474106080618989c80241098820a0410042a1f89404439001432082c1040060060a518c95020022448080049d2231164102a095540911800039c9081c29300900925020a27000a82038569000d4440590609a81c00c0100108ea348017a5042180000000000),
      (43,26,7,3,0x35883a3ee53,0x440116285054008d206c05710800b400047020d040a34a284801100e0d00001da18301312086127800088500292242504100813901383018804625b01019504405a44210005520422802c1e04298004198a044140a12621010453041511091049502030023640c01781821060d0a034006260290806228240021a8300008a3b1224126480209502000f6411205d0c100500708c413040081482528600b0214b80123b40054001a118a88102024604411c21010012515c0c003503281186824800860040329d112061014540494068a001924004c700623012200981a462500286034a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,6,3,0x12dd703303aed3,0x3208425d15628300444001818442040615404001a137490603810a0904001d010021420f266605114c0321a981d108046a00093000322e6187201142c1122b26308565080910980cf961010508800047828441b4184600001811012b421d22ae1a06010a6e8d1800e00c9a0610cf50888240210e0520002108009202013004042911050041400480809a2002005084921102082000c0056810851021f8c9300205d20fa704450040e0002501405200038100511072f825d02006498fc20450840b500180020820442490850020022c80809001410050444a1010064020248008420002503842012088857984302c9803800c58bb2840302c3aa25c216a40440c0000310c16c110a0f10000885040434f980c844808535086326a2441a1440270c33a26000648002b100845c0cac260194450333278214200405c0010482840e030497642c001015430102110c0c001110060a3545d21082600000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-249) 3440 3328 79872 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3449Form40

namespace FusedCofactor3449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6379339346) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3449^2) : False := by
  apply PowerfulCofactorCharts.exclude 3449 6379339346 59 [(-249,3440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3449Form40.verified
end FusedCofactor3449

namespace FusedCofactor3457Form39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6369493734 (-415) 3432 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 6369493734 3326 79824 (-415) 3432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-415) 3432 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x16b3017804080),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,9,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
      (23,12,8,4,0x5335f,0x142102019000405044800150084f089008061286104088000709082ac042a860406100008c82340b1192420120301e48080a8020915483226808085e22300e7acca0),
      (29,26,7,4,0x13d122f3,0x9082202c909c501d188290148052000901b0d090020020a02c2d7104804802a023a6006a441d8c0a124ce04140a00a36c402a2a011b6280281410399242818dc112b0032e202a0090090475a1a02820020048586c0480025009404a08c5c051c849a02208480000000),
      (31,11,7,4,0x121d47b7,0x70041484158820184042e460031140e0834290423a081a0a0805198088052a504910440260851d8c1401402405e613826041004c80e0d10844684008c26201c488a89180184b20200350200c94aa003261994050890206d0a808ae1a014411001f0548049118e02c00003a5062c6148219090a6000000000),
      (37,27,7,3,0x165e211e9b,0x242030308400004a00002c05280a3184024001420800008600000800038a00c08041001010a080008aa2282088281948050012818900120011000030140400200000144000ac80045800810100800200848000000090802000804040800d10009a8001140000020010140600004400240048c0a40050094c0a08820a22a88000828404004100818028e000080000308000082140012010c6280a501a000029000010860602120000000000),
      (41,6,7,3,0x1b382b50737,0x5130c2c0228066841424a0039a4402118008d07060010263644b308080154207c1004892068d00a8088001a0bc2070a028a484601825103043141409882009a88e10481000d74245842a02420c1002730142138340188b21022a8020a50080d8302256219200024c23522060d8080528200aa2042688c0160e421406720041821202a10d1217580040904388ac80208c81414610604520c0310928a0287021e82c000880a8058b024890041f0215400808669136320400307058800c420112ce002921410b300a201a18645000000000000),
      (43,26,7,3,0x35883a3ee53,0x1108259402170406a08411274a846000040c50061c03494400ca1102902291024142a51001a0d0711000e8c28250004a14aa8004480042c60480288094090c590a0820a051125000f4800456000001926008a23084c0206026004c905833801c0420b306802402839010e500d814409202a2461804140004c646110830c040070918c20440141020c15909218bd001142014080c3a1298e4401120324412045c81480124608900048bb212803019869140041a4030519112b40a100001300a03818444115a4300401f00a0037002108159881a1805010448040321a2013809202274a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0xac48810e8010c47a3040408238824084072058101d442518021004207b842548400e923802020ee820a899480308801c02921270214802040ba2a14034c290860810043b30c2042e20e00c09056a2a2402043a000124aa484442c1613040c2981340820a01d20a844300091603a841491062a2062209b28400212c033080251a50342210dc4010e2838028120569081440823210047c0420d6113e44002802191446044c004989186842074c222208217004f24012089a1092845800211e0016109ad8046142012450a00604e8462009590680507006256a0002a26109148840d012c2c84043010a1606440c10e2c02288414704c23800819a08c488820d85a2488008b28a8140a02db80c04018004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x1000200301068102cfb4820009d20111ec244c34851a2020001002884a53016261c04e20000002418b0000000c1904888928c2e60a4010601000a4118443008010001c11040040810462c100ba8a1ca028140010008910c49c0a1440dd405100c8000044020c0400044860c03000002883017c98584e1201221401780aaba84a20d0932e80214e4b40810e615c0d31408456616b62c040c44008200600444220044031032001c2e40b01358180c0d6406813a18002604601100221110030020811118101a36b4335108146581d4338408169394200ba648582290aeaa80f4014224024390d0c9f40208a000006018309100010182011000009804501dd8114281c918048800400140a229c28ae8041a21040810010441c000400806110c41280040304032833a18a4888804c1800000068c1200000023905c3234065290880040002022c519619121bc44025c8002096f9a000b04060020006d228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-415) 3432 3326 79824 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3457Form39

namespace FusedCofactor3457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6369493734) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3457^2) : False := by
  apply PowerfulCofactorCharts.exclude 3457 6369493734 59 [(-415,3432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3457Form39.verified
end FusedCofactor3457

namespace FusedCofactor3529Form35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6282561214 (-1079) 3360 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 6282561214 3304 79296 (-1079) 3360 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1079) 3360 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x81018008e0010020c6350640d400020008804a08d01e0d600200a0005112000400c810000862430e0a5c00ea51289d7a00809400220462861d40808211009410a7282830008410c800000a02085332120e2708fc005920827880d664300a02480151354422496d00c3120008126089b094acc814121d47b6),
      (37,27,7,3,0x165e211e9b,0x1004000060290429020100012004048220000000002c94c08823140231000000810160d004001002110000440100100b0100001005020001060d0004400003d0130804110d80000c0048006204606011021222222224204403031023000900180000d84410086405e0000110005830400020500400004068040040110000442004001005834040800000462014620881949a000000000220901002400040204a104a0300001004000000000),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x1124030689082440287180a0ac2205003920034414a80200244ea0c3c0008172c004990084530e20104540a933100329000940154239251888069104980000d072c63ca808001a01013a34000032808ed252016030a84441540d0149a0521020a082a00278411060204014e6424258b10418845003012a0a81906222260031334040121c9690408049528202980026256012800a86092292706108006261040072082882a3540882005110686c0088ac2024c820c004619c8822043060b8030c51048401466004da001143c304000b03a40968406270031c02090cb010498081602880000000000),
      (47,1,7,3,0x4351b2753df,0x110809186a385a10a6202e10b183802f8003344032a449420210128ac00072be005400297084104b845271818208d078900120412fe2026290001000423016220001d8c45540228a05000e002011d22e01809a09080c1011006152168814b81894a700c07404900822ba81028c004580484000414844a34c9810230408a120605000308284010480889d9405213261e05440c04406e00110201200e070924ba0101f10424e050540211802c00c100c0804888000409148a3421118c220680204082c34a814069104926002100848530021263a2243124d023124001080ce0502a002080021618409820080850408920102044851252c14f0481100000600a404c8104108000721400880500c00c60000000000000),
      (53,21,6,3,0x12dd703303aed3,0x1109048e09d1080000243403250a1029000c22405700068108711c81099820010412fc104c460084418043329601a310300a028001201640a859710409c22742020353c102c128c11208680394000102e0b9b209400801102402418012a0891a40e98842261446890a220d3c18442400a20911000283600c05428208000a4b4088028c000308284050001190811000d0020e8800121048481c00d06455c60888468f3040c0140002280ca0a4081282980a20005401810678b1088831d51305800c090904240008b8200580044084c40005010a08600018a008816928000820a150180360a0004448628012110c1e58222848b114322108cb812c48822400c12012044408014826ce8380400014e00b0924418a41a041e56020217221c810474d0a8134004000a028060472c034a66100c110803119041fa01040020cc840bc470840b00074012218004a04285260161200004845c8389048452dd703303aed2)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1079) 3360 3304 79296 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3529Form35

namespace FusedCofactor3529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6282561214) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3529^2) : False := by
  apply PowerfulCofactorCharts.exclude 3529 6282561214 60 [(-1079,3360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3529Form35.verified
end FusedCofactor3529

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table3329 : choices 416 32 [3329,3361,3433,3449,3457,3529] #[0,47,3,7,0,3,11,5,3,19,7,3,5,0,3,0,0,3,23,59,3,13,5,3,7,0,3,5,11,3,43,7] := by unfold choices; decide +kernel
theorem exclude3329to3585 {b k x y : ℕ} (lo : 3329≤k) (hi : k<3585) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table3329 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor3329.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3329^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6531736220^3*3329^2).trans z)) limit
  · apply FusedCofactor3361.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3361^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6490211149^3*3361^2).trans z)) limit
  · apply FusedCofactor3433.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3433^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6399145213^3*3433^2).trans z)) limit
  · apply FusedCofactor3449.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3449^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6379339347^3*3449^2).trans z)) limit
  · apply FusedCofactor3457.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3457^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6369493735^3*3457^2).trans z)) limit
  · apply FusedCofactor3529.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3529^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6282561215^3*3529^2).trans z)) limit
end PowerfulCofactorCharts.Fused

namespace FusedCofactor3593Form28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6207732909 (-2025) 2968 := by
  let classes : List (ℤ × ℤ) := [(1,4), (1,24), (1,36), (1,40), (9,4), (9,40), (12,7), (12,31), (24,7), (24,31), (25,4), (25,24), (25,36), (25,40), (28,7), (28,15), (28,31), (28,39), (33,4), (33,40), (40,7), (40,15), (40,31), (40,39)]
  refine @PowerfulCofactorCharts.empty_grid 6207732909 3284 78816 (-2025) 2968 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2025) 2968 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x9b108828089021890e88ec8101e60a0ba0410a54868080a98e840081610c071000c0049b02c5c5240640080000),
      (23,12,8,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0x12932280b066105201020d405801c9605409a09802988044110928eb9608a0011246f00b31020e446900000200449431012013083212a4988020065631400048040e00b2b841009b9442047052b01802a40101014412a109000080c20882e0415a0870100870800440700c2271200300a10434040121d47b6),
      (37,27,7,3,0x165e211e9b,0x1c8408f02c4094689509a5240622a0104c530de4f90000e428c41940e18200370641b07828823312a80c0280a62a5008693408a30c0a44888302d1b2ce0fc024006d364a0425241f200099998158064ccc418808c11999300d40cccc80027c12521029365b001201f839a6c5a060889128186288164b08052a3280a0180aa466208a0f06c130760020c3814c118a1380004f93d865190402a2301252c8548b14811a0788109c0000000000),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x12a8103100100011ba9085a124dc1140110450185210c0284486615300e2408402251b902201442c040ac2b61c0031020001120a04a66211658000021800c908db0951820140010b88900820c05c401208006d0802414050331040900156014385ca2808520c30d3a4000a47051010040f0010603a43a8a4983000880142998004800081520790c90886540288816c8901387008908d8254509184066025140e812c0560081430e3880124242300e4a0096460201930f0821183201a09057000411151412612046c3200880506701802088b042c20822142100046469047c018454080000000000),
      (47,1,7,3,0x4351b2753df,0x129c1246b2082090e63d200932083c0e22a4a06a8c30040c80401010a42e9052e02420ca0c065a50464384680144c0039300f92a000d0408032082000341880522e544308130004051809204a58e608d008002064028281341005c8183dcca20a044540002aa5c3270084000081a0d020005382103a225062c0308804a020000dcc00008304030684741192909498d4501880a0003082110ac84c0208b3206439c05434040428000640c0022402341084419800a001ad3001a002b88008c820010f50584c0c884200901a001218a802864ec41a212d48a005006010a2002880a0c029400182a402008013083010044047462c04138030c860000818124000104428aa4022088004705280080002800000000000),
      (53,21,6,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x320ef6a000a84906020a90122210048af18c0102c8648a0998a18a0869480627905a349120614a80040880421485129c111624a2001d284800c101423b028825b81101450424040144400209250036000cb0038c012b81715c00000c8c022441200848648080886f10880468d0e0438c41ab42482920e944c1b1331008000c800107020a3416047e32815c000f04e8c820d704005552b22051883a262805a18b02872808800c142a00280c19002050124145801430392c7408d4c58d9402c0814c658810960d42a21096092c029e92000e842381de5200054700510300508490048000c306a9c0802808000016020808000295882000560284c022203e2540a889647a9000412c0d71439041040a68000018c21420402014124212211013000020209430083090246001ede24811a11880240a038000046117800000c2080080084586e01d86490b30243101181511408366b808020444918052098d306ae0446020092570c27808a62c88014100640202648f058408c4a451124420002880421e0583dc4424100002000ac2226c01046408480870081401c2080200c864d354dc80414000a81c8810110025d49de7c1846d44)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2025) 2968 3284 78816 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3593Form28

namespace FusedCofactor3593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6207732909) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3593^2) : False := by
  apply PowerfulCofactorCharts.exclude 3593 6207732909 60 [(-2025,2968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3593Form28.verified
end FusedCofactor3593

namespace FusedCofactor3617Form41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6180242201 (-255) 3608 := by
  let classes : List (ℤ × ℤ) := [(8,17), (8,41), (20,17), (20,41), (23,8), (23,44), (47,8), (47,44)]
  refine @PowerfulCofactorCharts.empty_grid 6180242201 3276 78624 (-255) 3608 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-255) 3608 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x40bc039ad00),
      (11,3,9,5,0x23b,0x2e4436134c6876243802a04ae1223a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x1d0834082131088880c0c52044861a108152101c2222302684040e9001c1222a100811c902291580242034f50c),
      (23,12,8,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,7,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
      (31,11,7,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,7,3,0x165e211e9b,0x103c4084e0a916290231180929640ca320805400027c9ec2982314273b001061c141e0d826005523310454650140340b2584029225030c51362d0304402403f07308149b2d80004f824a406a0666641182333263266620c41333302b012920f90000da6c94086707e0120110605a364518605224a010d26816014053151046625500320d83c141c304006e7214620ca1bc9f20001500826298134a480c46204a344a8390811e04000000000),
      (41,6,7,3,0x1b382b50737,0xb10002341001342c800c92880452482282041443204102081341849921820834a14b0400901980903089000244343002400c2d828210506a48250a412540c2850c0a09823c419026401e00990a010608052930c00c3244012184802a6804c80590c014028032600a0140194d009900b220090c24015261801864850083040294c803c013204c11e20c8281850a18152412852092b050420a0d2180120061611200048860480cc0481106942960820c24c90c1240820410261141020a219251008a490009a16400416200046824c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x804a14a003911002259a14c38721048000485084841304071159844007003400b010564dc0133c03242140ae000290000442a04081048041240904418f803148c400461040010011003320928280100242482084020100200301e0eb910290065d6252810102464b2053200308006182004833e1a036440901200062030001088000074cc00201622723882201d4349282427e11400d003a2834e216aa8211830500228101028ce90413420a0b221612a20607c8415220492008022a80001414110874034192840e010202808a1a3090d4082000c1828441008862034a0065805535883a3ee52),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x4c2600220a1e0421ac80c1211c95404f0108428800028218c0230700394a8888102c02130c000a841208020840c4d4200a80d1a82a00301000ca13000401850d008281804400409c195f40042049400040400b1661c2258a0040b61422440111020154062014000192000038b012601008a4dac08119212250015c31480305421012dcc521213205860697602c0091c2010c5212c26a040900510000950620810402901831708915053410041650544887420c04a010408230548000450049102b21a425184021c4801a0374b030d0264242519da40421506009461d400522424c4081ad9288000324068e000024c000140230154020444011221c36810028d22183346801010003490210017d4c0c81001100c0a0805850c010006429800406002a2ac580a8021590810820082410a8001864201a044888a94e007060018c20a00008b108407901549c4241809ac210382822003219002d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-255) 3608 3276 78624 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3617Form41

namespace FusedCofactor3617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6180242201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3617^2) : False := by
  apply PowerfulCofactorCharts.exclude 3617 6180242201 61 [(-255,3608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3617Form41.verified
end FusedCofactor3617

namespace FusedCofactor3649Form7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6144057321 (-3551) 840 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 6144057321 3268 78432 (-3551) 840 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3551) 840 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x1118211504496),
      (11,3,9,5,0x23b,0x4018c8048002011387985610149800),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x25aca32c150013294180804440700261c89c3200701110080c14a6400541a629ad200000),
      (19,2,8,4,0x30af3,0x108d900504840915c244137119e025d05042083612a14040a1718a0402030840023920038d03424a38009880000),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x530b809010881205180020995240a406e09580a268c96b004548300280828b04712202020001a408000ac059681c0130020222202006001c0b4f01a8000812c000202022431068a0a0a0060851006b498b2280d483b01281254c92000c502408840080e8652c2edd0c),
      (31,11,7,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x80614840600047601168aac08248905dc92204808000040bc0b5a68044086210068510ac0a328a848a160600188ea00083045440102104102101540941306a24a0c0801e20800c020a490800c02096088f10490010000084081ea00085896380c9c308198e01e420220a48e22320102109c418a26003991030014203c100a44000840500088a8910302a165e100e640cc100c2d3458229099006d8848e205b01148030180a04c82b4140812f4ca2388002d1a51084c6080040c1049644c840480212e2042094c60000810ba408d1da302010a401908280110a500204b602800d0e880000000000),
      (47,1,7,3,0x4351b2753df,0xc50508248008802052185200a0802030420008c240a52314118f4000310402004680000825a11120380608002200147008102491a42f8910008d0d95a02040020501081a2c116d0062230208a20080c088f34188099004200540021680840200416400200190170e1c01cb01188ae121c49004482100404420c8e25102514952002d17206800802400b30210c844c00004500b03165380024c000031500420406c042a28c4033700a0605525b0812d0a280d901488100402009b20b02a619142400048108a0906146c037080a080048a8021200400a005f6815080a1706362803003464c748104095810614926a1c0400c0902003d5841198041a0425c849921820280fc9509118e82000e71000000000000),
      (53,21,6,3,0x12dd703303aed3,0x108c11220c4200c8501680a13080465484a988049820500a04190243c80004f09102811606881404088e0001c4409818244224181a021226191210064822000441262e2010002011d2810a181850816062106182118005e04204207a0b8440201008872004107e08200500c810c204c0291021492840898b00a430940346a80482412015603b400c00b701ca08880111053a01092cd242014009303c0c900030445002888301430129480c288a18094a4061446088a00511060004981e0648004021259a48402e504440088829c0768018016e0354024120900ab1601486128068c8810a4942044e0190218409805002083f041002708804020110e02f02102103d040c420c304230140850c0c2840b5c4020004023a3241100022093004244c3224200c0c1221120c0d8111c0003888101408b03440a00487900009e1224c102805020c8008ca90953100864280b405098421182244188412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x124409600280404e6080230520207c182c05004001439102900d0c830022d010200444080ecc04e800232c9400180a00f20106813041508622ba00021a0041826248042c40462109544820240271144060e003520808323102408420c5a0e242129034c6890080242410800210b20b0805400400b81c741c1080210808a422d008045424ca0083508090b500107101c0006221220040133688420841100123961020488868209166242088b58206400504408848100952019424180103016188a02a011b88004034c08621300000ca8800c2980304816043c6540508801581411c00124c186c390c0005840441c02481a8408b208766012208090300420691968008140210240954100ebd04a0012422061c003982441601440d212223094600020258130ca140d001082084f0840e11282a510010b80040119a898094a0500260c018eb214008a442005082d48201081311048800224d698281c00826800204d10528a8040810203167480106828e806011c00012c40838184164860010ac440a9122014400705010a0182f10a2803ea4008040872405a81c10c900288825106001098415888284ae019002000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3551) 840 3268 78432 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3649Form7

namespace FusedCofactor3649Form20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6144057321 (-2849) 2280 := by
  let classes : List (ℤ × ℤ) := [(8,7), (8,31), (17,4), (17,40), (41,4), (41,40), (44,7), (44,31)]
  refine @PowerfulCofactorCharts.empty_grid 6144057321 3268 78432 (-2849) 2280 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2849) 2280 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x2608a42c2216),
      (11,3,9,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x29c988141c2000626411840c28948810c92100b04009e2080b1088d5081340c02504864022a088455044f50c),
      (23,12,8,4,0x5335f,0x8d3082c07100a84a4ed0801a15200866484ac808745101822381c60115241a0a48340e3008b044703a288095901043324342a407684001509496038811a61005335e),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0xa56640a24c1136118900040492da018a89aa2101404900406b3218b24104f13847e002664241c00501042821900001418004128214e540410880c50c3a80a0011023af401010752894461c14b8000043120080190200288900c00401404680f068011009406a0001018c6a0c8700080110203001121d47b6),
      (37,27,7,3,0x165e211e9b,0x808408404802000401838000070084100821001021020130000000c8a020101404800001220012d200040209040240014a0008222004440002211001220000044803000300420418204100800040300900090080480048060100008061020c1020006000600910000022400442200211100222080029400120104820100025a400024000009114040202818000000640204204024208041080700000e0401000200d0108108089a1dee164),
      (41,6,7,3,0x1b382b50737,0x18c8263ea5752be32098fcc7d4af8c8064131f52be95f1904c7d63ea57c64132098fa95f0af8c8263eb1f52be3209904c7d4af8d7c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8260131f52be33f1904c7d4aea57c64131898fa95f1938c8263ea5752be32098f4c7d4af8c8464131f52be95f1904c7c63ea57c64132098fa95f4af8c8263eb1f52be3209904c7d4af857c64131f50fa95f1904c8263ea57c6be32098fa97d4af8c8264131f52be31f1904c7d4bea57c64131098fa95f1978c8263ea5752be32098e4c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x8008c08154a8425762000802883b24852128602882086612214034084091c032004409d8a4550d4080d08a0408c003869948141220000001a688466c424c006120280418a90904024474201048023a030a090042d80090208cc0a02870a01aa00c304a101453894000972c2f0200808a09709701820091000c1925048006650a009e04a81000100a984424cc809136811106c424403866021890a2a5205c0a29018c281006a020909200471e690052700c43c3260101885804c188402208003a824204864828ac280440130d511040180e7a110410d080962620008400a88600f8880000000000),
      (47,1,7,3,0x4351b2753df,0x120820e18000304a0400400550081242009050018440018802480b4c63419020040218401052b18000019000001e030418040a06042882c1a4288418a9101221d09410204a00808980885408e80a100110445001210ec70320141aa00028000051412121032014a001804414adc001126484224700940410580094101c24641a98021b42c20221849320100240008442301201048c940206a6007200131400080c40908088b80521051072a280b840382010e45044ac400011003644403a00698e050008200930194c64521620042050400a11041404003015838100110c4d303003812b28a1c1ac010248c904502ab18080010218811c1061db104440801f224b014012c0012752a0601471204f004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x248176c2800013648418092002425101118c0221000c18d80c80a4c848100b0320230411018448ca04c413a2040440044854014a9420a01c0c310614820c4120183298801488a0482d480116005b4000300a201c81630181b810074081100181070382f1cb1000088212105caa0054021b4680021b8000280882a022a8080842a45215080b4a0020a02842184801828a18140d0c0021012d0824031c422903900b04000c1650a4005a4061214243012d001281341800106804e04a211c6012095a4042001858140c28a0c0090c210a028200296808542512a108080aa202a0880a0000ec2000b1682015002a9d04242088000469c7a0e07040c004488170040ec0c023409c02280602016d003440094a09028894008ca60c02411820943046181c028234a94015091000101022e41190298910c04410624260680409099080980d8c1800522018c44045212002480c1093600000a1b740922d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0xfb0d381580440022000c4080211204b59219820b410085b55989100005800c621c81b1c60aa02840050200026a02062c39a202816009a002804000c2f199416050081201002606200200002d1201100104b00941309851cc1602020086800080080a10808401886400db035204898184809c11a93218c100f48ac054542a208000028a0200480482a2e0465eea20082641dc820ee20e12000e9809087160aa8446810008000c80c84449050580000043000633562201029c80148802c5b34470b50c282498a520130145c8064a4980a1c59600083278300c02400302400481a044020480002810d94800000000804000408a518000e054000241814382b12600a1c4219c04c903919402412114402020005840810040840150480001080a41001001044208409811850523544a3410800300480388000045060000d9000880842084082114c8500848a0ec520b18501ad68030080010044800664181f22442a00d84950a42f03ca00088d8012e00000004a705111145302450110c40420100050520432d914c10828a008002204100183420080040c808006380060801000543160145f60821040a1400a005d49de7c1846d44),
      (61,14,6,3,0x1713e6940a59f23b,0x199416a4880860615a90fb1dc126c1a091e113a144052300106e18c480e24264a81090036ca449747332af83484da9b85b8c61034e4b1163dbec848d230a10221351526a0762878440d399768a2152f7d04e165d9c90002d214a01c3e25001150071641280c262c032c0b002e168d42a283014401ba289821069ee0ad8a292584c7852237159c505db9328090468e85600a38620460a40358c761a625789bb010463c3803b6480061fc726f980a9025278bc13d954e842494060b072c0650c602da8a01e75f2d11422a1338a2008d1462d3c82ef8469c0a90e8bf414ed46d8cc88c3245ebebd126188998db15b9417e8b84a81cb10fba09e5a3145980228e642a2144527d73c028ada031c5301a706830149010b954de41e8f25204a80cfb271fc3800936e00e1e310006ec8f5232c371ad60128310230e280350b8b10480a646dd051cd4762250f190d24a28da83beb0420c8a2ec0114060a2a158b43a00681a601a32180a413470054400523e1c029425a00049ccd343905f7a54228b74ce58110f0a3742b2545642204284258909bede3446939604318ed0ecad90960faa6671749529b6004840a93212380918c3b040062501142e443c48241b241dc6f84ad4703080892b414cc08ec196bf5a60dc4)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2849) 2280 3268 78432 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3649Form20

namespace FusedCofactor3649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6144057321) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3649^2) : False := by
  apply PowerfulCofactorCharts.exclude 3649 6144057321 61 [(-3551,840),(-2849,2280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact FusedCofactor3649Form7.verified
  · exact FusedCofactor3649Form20.verified
end FusedCofactor3649

namespace FusedCofactor3673Form37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6117263887 (-935) 3552 := by
  let classes : List (ℤ × ℤ) := [(23,4), (23,16), (32,1), (32,25), (44,1), (44,25), (47,4), (47,16)]
  refine @PowerfulCofactorCharts.empty_grid 6117263887 3260 78240 (-935) 3552 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-935) 3552 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x747084878cae149101c151525215c4),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,8,4,0x5335f,0x84b016c010c8304c54d02830c030082d088a241012710290039502d001800988c02464204ac8448434002481841682901043a08c04602980044046280160a0000000),
      (29,26,7,4,0x13d122f3,0x12365140306010262011021e90c8109043a0e25462583500b03800cc300272c540000a3842000632144030410171944001229144a2400114c74041060114263000210e28000151a7200619800e0680560d23152382e104840984bc20440232040306014536240000000),
      (31,11,7,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
      (37,27,7,3,0x165e211e9b,0x10c2001120090048200048001500081000b00900240200150a80000014a0004120420480080804041080060010840400808414000028200c0c0c0001900098031000002300410082026004080188820004114410002088c0081003002080410162000004600c8004c000181818000a00001410808010108400300084101008082090210240000294000800a854002012004804800408005400090002890048024000218400365e211e9a),
      (41,6,7,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
      (43,26,7,3,0x35883a3ee53,0x2e1600280de408014a110028213004a000818b716224ba1020000865208408e988024042644d24106040000c642114b168002388a65e9020505a83640a03018005101b408e24236c0132128834596860106604ce010f4d0a8181126a22001404200044a0107808500181131800c8a304761081009888624a088084f00e330218726038d2342040af02042000010012411e220d20806002124a080600208f002060248ac1905215501081041081004544182000ae2300040d0a242a298a06a1142c2108c2044028b5a07a0400802024089267412248206aa2d100dc4040c04250c0200000000000),
      (47,1,7,3,0x4351b2753df,0x40280600630210000e42801005202640820e0902200000c2242892960a4a08112402040c204c10040454004100042c00084067028086249a04624a98010931d1124c004201091a540a03488240d004081058451a1088c6119110000812296006080604000a0a804230050080f8821272401c0e124962037000881024c3c0a881808444eca0290906105080209004509030280146993020460a4200020a422020518008b01a024804115d7031294e0180830a90b440a541210182022008e91700c04d140a001c00400ec622aa0110084602c44011013148000831200240825f938c0c1046832e108209708a395f002a0014042025158001a20195224a16307005f0006d085310170862101230d470800000000000),
      (53,21,6,3,0x12dd703303aed3,0x102091b06081a0aa08b0200504a2902800b240328c009320e809800902101085e680c211262841185d4ca0000044a340484ac020304231866088444061e00070540820030310e30019894950270030208715140201144920a08a466008580b000101f0300865932980081408916881600800f08922206a02045240528988023a2043a42010384800a2101d441a1011b8802441a470034a00090083458228509102121039183080da8020a6210042328200ad80860c4e04242044850a20d16080480029600712c112008ec4042c115c042280090e040212e1022e2008c8a5012510202b02224887800803408b4488140800ca64d3080607c04000680d0803312882824914402014547082060072054948cc0063846060020815070003c30111088330c621060201a909016291000002995d0c410a32442180b3d08404204800c80b82648018a60126800a04a290500206882a82c08306c482040000000000000),
      (59,16,6,3,0x22b62183e7b92bb,0x2108d000ac0904020082b0c06095c0808081400314360209e0c054200104150a0042418301610c88053069002881801f05008008460128282ee00102600c30202412008540e412950052004115007106c6002128000221e69c184020d02424a02100042994d88a4040481063404220888c050408a140c54c08204004820115a081420a44a01024002502784826180842341010008200ba48012208232422340502000886024d9109022a961d204c100004480482141112140019c100080608b112201c84840600cd0300050400888908061002380a1005346200418545489080a28320e0836240900859444008c208120d003788460852e20050908a0ee10848000010200049a01308cb138b00302a004194411c0041624132540033308c2000a0040148c834b548340208504801100b84851809828004410a8ad8108c0100a206e480b6150000850026046b484014102004d00004249e01287300802a2a00630240002844a113081230c81300280c07403400550c026200d51600201b42041b2806202c000400018301187128e003e660840a0042806205420496024c020134840388c011213908f08900022b62183e7b92ba)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-935) 3552 3260 78240 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3673Form37

namespace FusedCofactor3673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6117263887) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3673^2) : False := by
  apply PowerfulCofactorCharts.exclude 3673 6117263887 61 [(-935,3552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3673Form37.verified
end FusedCofactor3673

namespace FusedCofactor3697Form36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6090760661 (-1105) 3528 := by
  let classes : List (ℤ × ℤ) := [(1,8), (1,20), (1,24), (1,36), (9,8), (9,20), (12,23), (12,47), (24,23), (24,47), (25,8), (25,20), (25,24), (25,36), (28,15), (28,23), (28,39), (28,47), (33,8), (33,20), (40,15), (40,23), (40,39), (40,47)]
  refine @PowerfulCofactorCharts.empty_grid 6090760661 3252 78048 (-1105) 3528 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1105) 3528 [(1,4), (1,8), (8,7), (8,15), (9,4), (9,8), (12,7), (12,15)] [(0,2), (1,0), (1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1224228000c442a0184381082225c4),
      (13,3,8,5,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x320078a4858162800938800421808040b31d0804054a90d020851417480f311d90448741204241405362100000),
      (23,12,8,4,0x5335f,0x1038471080fc59124212ae80054005349030080192b244451a0700011182010918512c847520000e08820050c4d0c408046110bc24000308080b00480408420800000),
      (29,26,7,4,0x13d122f3,0x10a010108428274ad628804c12004111400040e0220051040012620b0c203080909b040259c00c85c1c8450e0811a001389a20822c8e4402c408185109c1d09801cd20106cc4808600186823340010450022038100014441002418008a35a9720a10c40402853d122f2),
      (31,11,7,4,0x121d47b7,0xc848530058c29040001d283231c058182a4024a882200384570d00040da150ca02844940064c3010064a56404006a48c00c24038911520046131a21088d002640706704c08201202f30b18280280130428ca092208c044029514100a3211d040d0106852080188a0708085c8c0ac4100ce00829080000000),
      (37,27,7,3,0x165e211e9b,0x8384084a4a93201423838082970086120825401027cae131822102faa0211614048e0583620452d210454219140240035a4028223014c51322e1300522403a07688309b34842043820e5048066647019031b26b26c604c071333009073820e10200966c8608b702e0122500643a266519406220a012d600120144c21510425a5100360d0389114344202a7a04220c643a9f20403520824308074a080e062140264ad290810e089a1dee164),
      (41,6,7,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,7,3,0x35883a3ee53,0x280d020324501a61208071801c8c042c204b81a0006187851000b2400cc50042c11461803a0c18408822710c4006082648086a22006c2c1114008320558a8228009c00410c8c00210c1c928920c2a002900d48c8003280829524024412d270900405991800c8888c1302a0890180144234411a3484844e5004080c11043c800a820a0810940b6501605504442a180d009496e20298000058b90100b000202a78c61c160000325112c0223149388550052001298011992205441008e19442013240269d020007820ae4480080aa50458009280140886a0a031c2804486122c18049100000000000),
      (47,1,7,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,6,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x116e40405004620e50c0002100c621103105a26a84009942610138111063300203005a048ec80d101624280040330204030d24a910036100201106ca191400d0251846620040b01080580b2802ab5000000e01440c0c95a0020009648025a090118230340030440300d8100800ba999447090002700970081c4ca108124c2280824245031000851090ac88703182116044ae20229042b01908688851001184be080a190602c002642480001c0040001f0d896183500842009c2642050e490114a2184017a1811050208651203d60420a188ad940001c680c810c8104808114203406805010880b84000a202240430d10ca2080000b062880058a000140018b32082d56585a20011601424444000044166284102c08404118c44a2100080605065001180252208480200b1230d0066c3405a30018009028b007160000900440505180909080098824823c168040130228d129828d30001019c020c0313c400400c94168bc0824008a3414202246851a200010a0120706011ad00808a40a40c4140c5100301c88b0d040c02a604420260080a029401304018a0112008c58080180a125451234a4080430a10026000000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x8080204824915380000402240019008a040847040348880420b021063a01900f010602588808000014814080040b00050000002002d02b002000008002002ac192840880a80090008800100888002800022000c7202487000a004a80302cac021081180853701012201447800890a49010882203808841102690000620040090801880400002180001cd4684510202020240021801055ec00090200000000619129c01004898411100004c00804400410108082090000238308840002c84a0806002008042008002c02818608ae20c4800000002022110109000000121200004400601800800c0300110000242400000048404422020000000091833a8830c0a01a0000021008020030086909a000108860e0000048208084041001100801900004c410c8900401ca40c3000000002048201bd50400c2001202020204510b15940000c200001008c0084801002300024b204410880e02208840492848800f1140224040765080c4084201a9a0600a900280070920261800220000a0008880400088004800e808810a4c1aa000000800002006a05a0020000005000681000814094000048088d2030407804c02e30420682100889601071081028004c001220100004e544920902008088ec196bf5a60dc4),
      (67,7,6,3,0x359c281ba27ebc653,0x8048488003230030220f848b014c24850504c0948c43119320a20018008440a700290980868a7d1220140005800425308080085792261001887cc8a0120870c006d39ca00002902010810800840024301c80e01802c58a80c0c44d4a044321c2082f40b0328cad50906480029222302a008009100242003800410a16000024301ae21040000007200294b000a0020598a070b5a0013021204044b04130000c82143401e44458c064882140014410402200008906000c232092c0c028000004a401492884004060044001300600606305003048100811800c1100291e21302420eb4ea88068108223a3084101000382043006b84121780ca01530801782044050db228c554a30a65210a22010440088041502882050d5a21011411b124450001421060080a111201410028080680000f6008806012410902154462c638a000446021c04040c10200440002230c449089111444960e4160ac080180ab2de280403d80436a9810804c803180ec0228296d0666871216c00285001b6f104680e40402104a800092a400280369a00840128af0458460008020004c15230002c40553441e60ac22cb000046843e480d188185c0871252ea4185f110042008104101094814042400800590282208130a9021402908090000500c082526ab0cc0880cc8d42501c60580002f088002424480010438aa050000404c3924a03438031280c508804020c480806604920d5682604024488040000588180c2c04102c1828040004903472988b10980359c281ba27ebc652),
      (71,37,6,3,0x1164729716b1d977f,0x12812ad41a88501080a32460098444d13004131c28200d051883004c0d0c389482804144019111006cba0c2210298509d0a46006800480080204606828692098700271005805c950405489081362c0801a2823e30129030205220240126128400211220c4b40110a6151014c0a142400003208c81a400a2042200e20acc28000912271231084804148b50008ac348330229440020060153100928a133840610002cc7c20103a20188001c624c0068556050120c42020a00362805b0486200c10000304a2a710010104106011018484225a10cd9080c84d0042b0041a812801105000468310243b5531028d01000c184048034610002a46042ca604200102c0361684d2520ec0820280c16d0a00008008c2100bc890400030233842ccc101880c02400a844440050700040e411098280804484d300810918783a008410e40c4012642029256003341008006f2521550a420082104666200028809000a21589c8e105880510146013008490804230400529a0620040e98085450280050d149458010401406800861a64074280ae0440404844c15810a000180dd0000040034112485a201c03868b0842411041a00221f5031024ad0401851a22010866630082903b0000084180a21038091020802a6202242080028b40445119105012804e0592405501a2012a80001001042220d1a140903a2006008240ec00cd8d0463c00128e008a2200004048f0020652303053041324007c5094261c0082401140025451206c0200800062c00341e0023c404001d0424382b00802282d0002c11140088c02c452090001626008580810c16000819806881018002a1900958020a08408a1a049801420482cc2804020109060800000000000000000),
      (73,35,6,3,0x1eb22c742790b8d135f,0x1e35380082303280114578146c370000090895268c0905101f20411044550004425942165c8110065000a00000404c105ba9600184084c1001102080012002110060ca4cc42008a0cad670280ca3022440066102240400005044800404298002800440000041400e00c5171186d024030000090102040204000824040030090802820010010005100480205003433043c362c004600802803000840c50742091800141b0b1a08105b1b00615112004009810c08240000031000400021005006040004091850000001151401178f20a42041400c80ce8080b50a2894c82067436008cb600021840081420008000215c8559012008330130804000280102184200858104001000000098081100108808040082002800108800018160282810806e8028b4629401000504082012000200006850000300801521c59089802c0045a34044005cc01a29062da304a2c019d00110162d1001a00c884d1c25400806000050b000020002402081050004014a3168a00bb00840a0a0340c0000884000a002080100808840044080c80000004001040d080210c20400a0001008640660802404d509d42000080021408010c2000369880361730209948a28568080b98098014102128278f4401454400000050c48100010300500420001000460000012081840c80100244543006c6d04082c686c14000c48217051810800600a008031001a361e10661600502009004500040040020a008480600101208001020102040480000601205b0c47451803801410000011000a000ca10100091050000101220433001122062980a0735a98288021199298300442002400082044004190810c0034aed04190100000280053004409d34214d21100055110441027c04504818b25488480000761b140f514400a60620800e563c000000000000000000),
      (79,28,6,3,0x130b409e755186fd2f37,0x608820408800d0540000140068c00c88100040408b064a043c2d0e2820c821300080144058000840034b02200008280280a8426d803e126402102d20cc000248bccaa2308ec80c010da00000402008484808c02004050210400000251265000624002008041034108002e00184c21a0c14534080077c84000a6144404630000026a8787222020284306a1b902820a4f1b50084c050400050080102514420250644346683a90c490010481048804250800c0201b040481000450800888000000a06190104160560905000020294400000204000122b000510a106060010200800085d8092d8042144005a8bb830805012808040103100c010080a02c41401101010c1019231d0a8c2c80ac4164442354817840e2614412e1808130c85154b2bc5e388844024086c10400a00100105404110e0110090020880990802400b00045682bd8b4503822413a23490380d3094111a2130040bc0c4ad5600090218c0210010684012c209d24048c21c24628400014d0890201040210400ca4368f61c1181184a40a08000800800ce00b130663648128263200813140261881900000004a012ebd4b0a00868042222840010088080230482004081c0802464008100340014002009a8a4003864ccc08854002d7028410459e22032a6a112910c02000208148840b000480011800384c000680110042022822040000f080188004080c4008450880948e9a389145c088080722128036924052379030000000c800413894830019eb018102e071b103440388e11414218a3e1929029245c81c88862800b16d208220898e6514c45521954254a6840900c1f8cc2606049e4008210088844080081802a0164a8a006464aa80e03c0210120a0c120000608400045940031420000803222eda02288189116e0010002801a21000202518406b0012dc6842598418319252ad0016c0004ada3a9442c092728889a004ec113e318a002a8021800804100840b60580004018340110900041000d124780600e9530c1a023381d2c1e12a9594000040900200008118510240d898c7880011c9907600aa9a00a850c4b00594e06cf4bf618aae7902d0c8),
      (83,64,6,3,0x26873a80b1372fea31e9b,0x40c01444bb9800201b2a020580ae10020244300020062104b44d82d030c204c09440a203b00a0a8a4888202108c480009004c0cb401880244120400020e21624450122049002aad6000a690888005095000601048224681b890300417082422a1d2d064242540101ac801584a25a080c01182440822859c685008038c820a010208014e820888222081810ac0800412410072002811009800109038356080a03087052001ac8204293374026c04900070d060020003a042920220021060032003620088a208100280328804087280200184e08e0c20f0553800140000100810688b0180d0d22140351885c028c0145105002080482338003012e6020f0110809010cd0824a208017056908194b07500040b1490851ac400c8296134207a038221800469101460298a022019173080e170c1802c228405201798220a400c0649a6200000c0409016a15050411812283d4204020d054c111101050018c200a00c140002c004000a9380901925080609c09202265880b8721114280990042e31480e004811a8c4fc0850014228400a1002880808a11282461ac9080490ca18140140054ac2276102f80080881810c522210101600040c4140882e408003000442b585c95001a0482a00000849c0808050090a68028020048cac80420802204008080048208852011ca40b0458481006a68902a82a115141618640128a4801081400241d480200624483c8a044000c22513b4003008007040a4543480000a901208460000041f08022c140204c9060020280146403082502040040c04188214201a00009280c800480c0810800ce8260040a0844200408800f20304785b80440c00422109a422848175021800082220000e43005138000841ce7080800a84114031101a44001344117224c4248124a00011c5c1033060ea14209c52a2452104068043081810c2500000c8002419150000e0404012670c4220080698448c49880812720404a63888998101060d300c4460812c84d04e70008081a9048000405020019644358100006110240400c869016860100608040040a260e0208400421000265c08248c488901984003c020047044a92480211001610194690290062d800a00088864e884388a67008080100546c02071800480b200202140880084a010d4dcc38b01108001400b0a020880f10801280120605978c57f4ec8d015ce164),
      (89,13,6,2,0x1b3c3b902a6b59502770f37,0x50134900c01021a206a01a844200e346104a221400a200100620c8700a8f86a100100c260302009d014427024280c9701200410011083ba00022602aa50b221490054404900210c44522220855c060a894018d08034a8102080802256004d7141a2012800910801410c5c02043a2a208c52005560423808402c100228203018d208111198c4a802a2426a100a50c010c0c08861242020120489cac038068410c7508500010a30025001398326400805214601420b8000968d2105204508a908801a306450082241411100089109a28280011dc88b84042100802e60262161990b06800340041470024281216a441200804466d00800c7a0404220312b009428082012110818081e0a0781d800a208c2021098218e824911022099129040185390003350fc3407000d0000001940092100d2061ac232801018080ba9102ca4000b51001700885100400c03607c444001818ce744000408270a2090440200049d250894b040c1140221a0610e2280390206c8300915882000818c53d00011401554019b414001a1918c0103002025901c80410187a48842c001090186242604220001010c0e8b874820423e06806046820085010137a0e00060b02408a10f8006a90122412a804204050504811c80f90000209460426018821000e77094a00102041084d1b0e2c80412000241009a386c59084102040029487738004208c032103148200004f809c40905050102100aa4122404ab000f84288120683000382f64040508020b10300b03e21020970e8b8184040002210321230c0484001a10892f0c041009c04d20200604018c4c2c001416cc0155401440005e518c0800208d4480609b0204e00a2384302c220144181069488525c9000201104822872081000117398c0c001111f03601801004508807400456800129a044ae8080c0400a621ac3025804248014c000000580070161f85660004e50c0104a44c8220444920b8c20c8420218822800dc0f0283c080c08442402080a14806a4602210102f1800805b311008024112b4240a120071410016000b0684cc34232033a0080421010e889dc4000a0a2c844880044414122080513062c00884a885102504258b48000e8214031425008013260ce400520062840005085718410b00e01a9c890240202124308818184018528042b2122a00a918cc44408258c06020a20041a01080e210355002518822a2e10201d1841400844800a4022c14759003522008082040a9600858c0148a8301d508222251118420049011500494226852aa03220002ee084400410024074980a1207211405c8020603218040042b0f8a80709823004002280142229043163802110ac02b022c204018049640500000000000000000000000),
      (97,95,6,2,0x1eb628b476067981b8b451b5f,0x48114005025d938c0020528a8a492a0684400020448832409820402100a3483546032c011101106104919202512860c0b442323b2a090465111041242987003888c0a0102c2281101720104b082d04ac0c060cbc0e0c2400248c087204a043841063013204180360e0d0001a0914c0e0981c181d149118218514c100084250230c00e0862a3105085422803523010948000452812090fe3b74028a220004d63280068041b403823bc4621d45404440a10908c0b9388350a96010c22000906b01c00388190df560028612c028190428f016a0069c1000400f20054615639614a0f00860a03003040ec9488358090f00254a0401d490185a2001980c74f89044246942840002a10240b0662788d1000540c870032021fc903c8c206c0108464892110018048088113102232580809c402a68ec91002612212421555108094e40900001309d828490804b6cd0143b00202a7b80800452413688084d28a9d948807018074c4246c0026a486a032a40754421b0810084038011201444031904f228040bc010141081050be2001810132020e03701a00d26814576445a080481c50042b01119520010c442c019015400845112a8205104f0106238161972282500015a46e8500644f01724502c41100402060cd3cb823243309a0814024803f94104618982344585421102a3bc367144300004a0000f4e410680ad82ef1218008209062012de9304a0840100406230485124c0132840a0a0c8888981241c74847064c0289255a901442c2000204eea83090bc3010204068824b02025060095e1834218205948000401000094d020c2160c3d480305202069208b010204061e84860abb90200021a11404ad5248a01930710971c1240c888898282810a6401924509062301004010829064bda402304820800c247ba0da80b041397800029000061147361ee2a0442150d11620c8c310414fe0092014082c86612620e9e59830201004411a051274079130050bb12d4000520a274c340e2304079045020aa445108015404c01a1118400254c4406a10051c090082d11375140b25802c07603820264040c0023e8504084140401e8100a27904c601114024400e010804086c21157012a602b092b2001b12119700c0700894dca8a590808b64125100080ef2a02006e14059b69008490a0dc86400004813948084555421242243200449b8b2a011c8080d2622046440880900c004424893108401b02189e049fc2026007098150004588f23306812042a00010a14b1211048f97180cc0022d0c0495c01029520078480d608949b810600602830807829434e354315002780100041cb002b4078a104c0a01a430a00357d84c08e001c06b0480022184034a85608e4e81884842811101515c2311ee20e016c100b000a63590002228a0176e3f848240a51000094840625600a2150850462a308380186205210800419450c20c44945c0c1c0c838194482c00058383600c102640630410e1029027081892001218381e9830181a905a08690402740440a21a040281888e0070ca124104445310482a6e26211681830a452024c49043044044401a6031560962804201020c8126089102000110b02a4928a8a5020018e4dd205001440900000000000000000000000000),
      (101,40,6,2,0x1391b7f0d30552a832c3fb6273,0x85502810a40022248268c03e490c8491832154804521004027198a14007032c02a029a40902000082802216081260d0c14600b0224380811409e000404070088290281480218040942014c870550178000c4591e0005810246d4781492418c00004e904d8800520088504009c201a02032a21584b400c801a0070700e3e00ae5a6a000102d02281c04080110e1a55620244205c9816020a0ae61081001408421801102600b00005330001c900411222200910f4807234498508081aa2c10112a4a0100220018030a0023c3000241008450148c24020009aa3031280e9250410943938100000448001a8ad80c0828001c4090100a884144131900400508280c1004153082240022cc8248004408d00480c00400750884108460c0e022821520020004c420030a0851204080805a400046064048429040c06711001c024c9c8a0218859a841220260225085b0384208020d6439126a0451040908cdc130234041425032b0d14a1608e004064c808047d55002202000a0401809062288002000c001169211a8100148888134027b0a44a44840e060411800035970805220042008d486800003665201e48483242c020ac0a480080443be39421204c144002602801081130848480120200087a00c019090a218a80c0a0900180d94b314089b046c08854502504b00042a286a8036680484ae291410004262cce168ab04500420c00858ec900150015c58e05984b82041240228400440800f801160848003c00ec7c40880b2b105040464104028c13c924c4a00001300100090341c1148001014ae1a9434800c0040220405800c1331470820262892812a09480878a204c411125812040090104862108820082b54330298203006286b09486b0a3006020ca066156a08020884230904048010240d24441190228f0809482a40a48a3202087146641800d01022010018009614ac3a94040009441c16048004006400002919249e418a01041310105046a6808811f1b801e00090834400f8008110010a201241020e90cd038d1d400540049b8d0801821005106a8b4399a3210004144a3a90900b3600ab0a2a10006905205150881b106c88146694d80c004828180a8c228484c01802f08002024009090864408400a0320011419024214e3ee11008009281a8201a12609093c02533600000b095880210022500874d60000c41030381091291286f201640888940040ac424b4400180020008a230480c0102800202200555f10080993010038834294586a605214101620641d988481045102b244e13582008210e06d08522032022410acd08c20289c99201c004473018104a10901303100012d00808102450828600211900020025420a20381831084108857001001809005881100092099a200122086541004180a085001004c64114108a80404811c000a08180da8ac000910000040e4e148410524b80a46062ac8002012189405108041200061e20028600c00220040292a44041a2ac080850c9162700978448022224410049c00066500006803204400c21081400408433a82820340c9d02112023552c3844008101c0a205a040002b2d3a803e380707002c009801690d422a60202c021c801050880250008d904b9000018c124940f15b12040d0003c4d118000f405507099402148100c200940a04a0880701010003c8144080e1220680314185832408342200a08000204812ca02a01a607001428cc720100425100954260c49098493e018b2092220012840a055080000000000000000000000000000),
      (103,88,6,2,0x16380e9115bd964257768fe397,0x2a000104802578600ca0c02182a44e000028230038400204b113002052b1000516a310388029444412b05c000002000c6284858351006645040810c12013a246058a2206809106e5210002209950904828a02081962c8204000210121001046d0a1370082008a02063519020070a8183800400200591290082141492b302180a41193481228542604022c882202a3b48c60484001442024121a0900024108681921d40408280a411a0cb02386006404c00040042014648081068041c20288160602300838e8100200300103473010130c8410040072422b8001808262014a513a141000c000017029bc0008802040051428801a1808831c32386c10200e00423180224818048e3289800164119180b0149051242292424421310060200200090c0138d4800469948448d4d1240521c009240b2002004440281848c0a82080101316b00a88804180120423440234904300275c1093000090411e8406b094408784500040d401408020211012821b0000548540883408801b81610422060018a144a00603810010489e14ce0288500c0040502804005c056c80b8280050a8004346121009023100036110a830d025262b0010000b00020010022c11414c214150a33d04804940400291044110105ce8118950408054285c5404081a1c004414dd0880220604000a600b000281824611511121005454658804240052b50050c074294f001208040c44204f416830001408024a4104001ca0810c0f485a44002036044c90a121090c8081b60c7080318490211838490040e56a88020c7878300445290000102a42888240000084b20f088211e24c80008018226c482e2400ab81040719259012692001106010406984610008202043642320022301210200440814092c0da20ac80482b03094108420a16c20700084642c848001203c820811041c001d0686100c50361440190050020841d11d0ab2049050a0826c48969001c480001620200450841389800409d4030110200248581405a945561038880800004098920098c402421478800201220602468441a8048260018804a000145e0231489083204041b80a10001a0c85800020d801114882d6a0102202108904069541040881a201a20000485380a5800188a39200462a012200011584148240200e0640f91401258890064c0020290851014038e01846000ac2c68088441219a8030838044408500510026910414064005800900358010096686705ca8020188008c84720383b8811806244001000120042975443bac480810c190009008a82e6101801140a3108a234018a904448059e849990018006000b310ac40134a0209589d0362800102a088001a1009105151224a400026840e8271202131902081119080680080864081400c981c890b19a1258a60220051002a1906801800488038041a8802318c6f910000144460382502840828a40820438c00ca2012805010108c0030500a3434008632480404002340c02410c438012a982008a3584c040e662804b84a8022802914040082048025942830107041a2ce140000406407e228101021fa5200d0b502e00825814018412a0d3122a15801ca1801c71801000394444848088620d01540154084b4500072182030800d0052040004641826c2406a84302002008344095200050806602482201883560e385860022a0248000162000041d6004f16008a380441cc45c20b2092001501c1841b4100c0052448201026c0c404030c210210021449429a1c03028200400090310b600a009e0b600429a804240588012483280428a21200843430b3406c0451800618210844d06008124026458a2d024169c7f16eea4269bda889701c68),
      (107,29,5,2,0x27816ea9821633397be6a897e1b,0x140812a8046dc6150171920c048a0060a6a410308281004006044034645a0f22025098a28a100808e301604048320880c94ed8305cb00b084088200002e80082490c108881000484811220c158218840004056824216a8a400000080210890840c0220095002009a10419008d0c204c4608413889003cd09e1110031bc81541a28609904e2c07338103cf6142a0098828048a0009f89448114a5000505b01c2e204c519e408da8c004422600b8e01849c160a21a220958420903a13408020b0102804441b430060008201900a640058b52e20465a640de200a080000021d85800080118b0780202801c840840101602008221c715804405052688018d0716006847417800032000106000034008641041c114c222008440088028860318400100208010c862121218d13a8448109986e22841110281482300c608102404844080085a3e4360b00004054242a700c394025221200030499090008098006242411026f0098c049c07d214408610080000929819290802090108410900192ad111c6ca7900c81081ca1c2001099f00739926426404001000681a280d11c00140010038000960001022086194c0c0ed00b8a920411508008b340b4900060b04533c304458b4c4011d145400c8491c1973c04c56012024810ea374d220e910420d222280130d001d21041a2616820013b838303580420408a00082363000012162b561411212836c80f202020c78c89068522204c282a1d0045121823880432c6c85c400019476152029442856440035ca820f0a40028002d324a00a008548080120d9900998a1db044282d000084945000670000003a020229000985802134a8044002810460030190809020a0860b5a86e15002ea1a08008010033b11586832a1c16c0d4c6c10520aa09868b02b0242122840000203083888420006f113001248008000084208920f004a09880100118061ab6881b6a11598442215c72ea0103a0924012c0f080940096971202000a10002828000140a08000c10040619060a09300130868140d06739a0c00385328a80280016e08d9421857624512100a420a500051404050084c801084005094020340c2041308046090040005a20004484d04000345812024301204cd490b9e05a0e1808c9ce2146820009d143c2083420920080a108781600050840c4008678c24a2425562106080880728118180150212018010580c0802a00086002908c801200f0017020228000005510a117010045008281115460540000404610122000b0b302a103280a51101d09f0862402040888480914008226042e08010841508000e6000600007508141382a401115020088800d020080c0a020000080040044a200e2f50880c2054609020706040840200685120a08b25a4600090f8822688926050260b550c0337000b0b2108004400b00016c0268a0060210144000000c8c1028188d81808168604da8406480590215a63085006600c088990100001000173030140ec5bc84001a5d0d03121410020e021592200015680204100021184e9903a00438b304275504004420806001c8805102900280d004401980d35415c80180a5c14158cc9d2008606208600f02b82c070013990a861565a1c00a018909a002a903408122401300002087101aa4807292bc1000609481bc2404013402680c81742b1a935a42011124a002406008b480100c01048a5a0d4024d100a558744030c10484645900409040045110001208510114202288010011490041834101020490a41800a22102840c08a50120004896108900040942008020028060860c00900401ce8810880041418862003108230001942c82e3402c10a29a82718281408e12112b2c85151102700403324b90c000c0417408c59818d0b1c06c149b005c8002294204f0d415040342010a10445244007000884014904a04400502107205088100d0971452900824e46b200422310020006480ec822882100448820587e91567de9ccc6841957681e4),
      (109,25,5,2,0x1752639f4e85b003685cbe7192bb,0x1c4540054ca4808700819806f080280008a827502010030000204ca16548c4c410405209b60418406424c4911c822c2e2780082011001c10a44680e429249580d9c44000809a282000010020202308b0083a49122e540000d20a0004921e19c8084050082088808390224028605230481c1044a823500407625520400320d0980004004840c4a028830e480840000100445003102294188506e00506950150936402049001200112008005462082c4a21020000082524010a1c5011805e0000985814f0a1501c044a282400a48c10c11570806084884010c0aaf42014010801052041c8c24021030024203a0882c210008810024830100000426801041801b01034630320106189a51c004080d10956850403018054aa01cb684558449008231425124598803750c0800c604501144800e0100055202124080090020620540400061c0013260210c860514000c281b486484e0d006033200507525103a519c000152411880895345602301173c602100068061050226204002604ef2852d102425d88202b0e0282887081125400009001098a8000261880e016942285553400002806884c4b0880209004009352018022c05080300900026c0462000202a08c418206c001018745e100258d400b816044009ab43c000930824128e809c072243b054308206824a1828044505192200c80b40201a01080004019180ce80419204d001211f812108004219081008a20a109501802284020820a8100144207000204580582284c0007094460000050820084004802000514b224880c300801428866c654880011401e8128ca2c402104450241070200202c00030223a82061302481040ae9180e18c11048343c0d204480945155016078402100006430800208052080640005090b404018a1c61d6d182507002c2c194100c0930038ccc20c16802002011200a352082020090a0201830500200850026a44032901a00352041280003000005214c00058000000626a02c4480804c0001c4c0018022109a08024600003120082c842200c00191c000190080911a02b230000000d000194250000060000a410256002c04a60112b20050802005060c02028480202082562802440200200b41821998e00648180414c1a1a0070520c5b5c31c28c010168485000130082500820008613000042010f0340554514809102581e160904418c380c4ba81040920643020ae22060001a020020704120511042011a298a40bc014400089531b308a1400806180892269450002009001080208500000311487000190a20d00d1020007021140040a82082010a200c0548428228804084c2100084240fc4240059024c100b980c4c0100008402c0201680980224c5051100a0c2920b020861506e122701c80b8a41208648001e16ac80110340e80158d20043d170c04001b020c11882a0200023101b20004806008501a200c02564801004820088691908b00a0000165550a214b403808c320000a8c8400480001524408708a0a0386a0208dd212045a50a7b9032001023220504300b00042031e74406203516548808c412540001cc52e045257050026603005839093096c0a1800145030984203264001c30001015023020048008124202550004038009144051031800818576008cd1245214620804910d510b69c02a9500c0601050b548458081001c52c8c304026063160406c00c10400b210000040609200408800421a0882e0212006042012189c10250400840140217aa8184010890830087544184189280120a29101c054287940d0c80003d00c4051c284012520800002042291a08231500080244002400490201364854054b05003b0508c14a20460051100400001080938608a029181090010000c85826001025523701005620a91041c090625030a012204e08088820805010809cc3c24900028258000153a24492e080688620202004000020a2c80800111cd80d4924a1380b112841c0044020800f23a1a209c44919213010c1036c825010411918953429902000060040205720a88000a0087b00cc080708092995001511c000000000000000000000000000),
      (113,73,5,2,0x1a75e89ae2121f33e1211d645eb97,0x440a801caaa2851554e0054088108848c88993a00005c9911312110b8088300808e00001c4040304407001018ac30b4909092d0c35180803904028141d00000002e0a050082615000b8180148001280181d000a8140c505109c4421088e422828c0a48020c228d0391689c0b144304012400a32218c89830644c611314009504004022b10224408d44020020a03a8808cbc020210100f4c4045704044c2200011f000f880004432200c6804e0980901860240641c8058d0c420342e4806426012742c0423084d8300011b889244762000306c863020a9003681891816c0095040c644050090101134b2202024028088840a0819294b0180d29498105021842110600400ea15c008018221080c480420288c0801031140420123180091234010208410200b12240060815190102a983c195408098a81083082588081004c80204046904300002ea434010100080802c257400088052019804b4b4b4806601280451e051208041f0810f8201048a078840034190a0110c22014260b0008021e0401820bcc033d0418020784362c1001080104308200420020d1a20c1c5a8b4200000042d15a38304bbc01402041483304a08100a00f7581e0018a3910402089c51800781a003248430060884418030849300026860204420012480042204061640142011058c1080420c6822010a030042893209820f041904c914200e0190a088d2001020012c4414260008ca90040600500a0060200953100100282049940c0c0a648105002001484128084890009121014821281e0040250c80c34b0c04c2900801f58008012404123c482024801001a00423009405302103280a40310802810a0ccc850600060a133305081649288028401810206008500452488214012010c50180a30804802841040400f082094210a41043c0080800020013511062946088ac800400029003a905404685880a82570025198328824410a0a50508224114c199e8ae1100320040801300221d45e40d52aa442410090082422554ab020800a042b1668cc59a3508140041806020001cc025a403380004060162908b002004012008010034425180382fd800c00a05003001bf41c0201c17ec00600502801800dfa0e01c5211600400802401002006884a3403010000e6012d2019c0002030081001408562cd198b346a1028008206a9552212080480412112aa55813d15c2200640081002600443a8bccc1944122085052828411208a60cc52007520a808d0b101504ae004a20010009a888314a3044564002000080801e104128421482087801010410a0090086280c051840240142089251005080302040c010a008a491408506664283000305099982840b0084601280a604206501480621002c004009202091e241012400800d3c00804a19018696180985201003e0a4209404244800489080a410940020050409328181814c9020a0040046548020300280500301004a988003214111a4002040025888284c018021449904c107820c82648a100702840220b1821008418d0440214013430102210009240021102030b200064908600c11088300610926000c0f000c51c88201044e28c003c0d77802804082906609410201401ee9060e2d45a10000002168ad1c1826c582002100208610400840041a3410f0200c105e6019e820c0103c21080068321402218440284c1600100f028904020f84087c100824503c5100a403300969696900cc025008a0017521a008080040401612ba00006104b1010200990040808d20860040a8c808154c1e0caa0404c54087001224680204108204016244800c6240210144604008188a02100918084220c00801d42b8010030442104205040c94a580c0694a4c082810c880a012020226964404048050111181054801b40c48c0b6004a8206309b06000237112488ec400060d90862101a1724032130093a160211858d009c13012030c0480c83900b1a02261100008f8007c400022191000751011978040420201e98808ae0a820020115881122046a201001050801464431913060c898c2262801240106114681c8b44e058a21820092818a0a21388842111c8450518148a8005c0c00a40009400c0e800543208050283a00000005c140a0104c0080c56185a4848496861a8c040170110601011c000038808060880e044246444c9d00002e4c88989088408815003955450a2aa9c00a8110258a17651dede0cc1edee29ba1468),
      (127,45,5,2,0x172a099c419697f17016967dc66fab17,0x600700449401c00614859094042818221488201da08030984118022150a00211216129a821346f0900200208004a02840910c0e004020351cc806200050241c50e01c41a218c206008401850c2084a21840116010443446004010d321457202b4a0140010205a14ad0140c4010348290a86921005a025400001880060805b8620101c4380a2060306c401934012002110074080150b009c42c0340700c2212104502d423ecc281400010204100488e0140180001813c82830098188f9210086c408619400a110b901032920000028c6738c400891028080100840299640374001488002540880184a902a88051064100444014e12401000a1164000cb3b10800c028400245822f2822603140412016840a29080150b087c8004486001400451081120602a748e49d01000a008004a9090228151288400a811128470200c261602088022b5570484a08804120000489001011008453100c05d4505824601a0b0144442281c4c008882005a28a20562003900021e000a0202be08305d0403010c011662060000ae0cb502040032062b4d01080429621c310000044010320622811060288208190020c99a400d16070141585407018000260e18b080442906182094254004c204120914c1b00d01510a0082330c042222024111880c04a288030a02a22804021910845221810389001002210909a08011054292692a280418a004512400a009260892a98244513026a822052020e40128088041811c202104434100c36a80a488c101724000000211ee83000440c49204a00011188451a8721020401e00400620ac01401d410203a1921a8c0018104003600046415102440881091201332120204a441664184104463204180848660091b81064040396420d0025040026b0040304082491262841c211c22042060400804864511111020c58540190410020415a200366489209040690008a988098108a042181b050008002550c5224483c2ac09060a420429440065202112101018a60660235210000348021788452c8a2005a00001441a331406000227eb0020028409fc8008000804a802540092105c055a283042408005222b007822898116140c001402820221808144c201089059a8003c20920920bc06c5905100010048081004c1168601004c9980250d0858089401200b429200b4840442012920b4a20c40402c80ca0401000441341d300480002204bf34c60015020b102b11e0339020150809422074a00202148a054849409c0221428a03001c01c20420c1982c11b2800038d0000200111109b00300b013632026307823130300460800c084a52500780018260801091910081022434021c1881855240640e08085204c08864604a4408012a0102632004c800211a034c000e089a2324100808108880624830a618263462040446e447204120319191016b10000080030834a442020923321a41208084c8087300010c38020049181810318c6284605008634446024040811a40084a85610100185e98000400284b0e1a81804090826092030380590018a82580514444000400a040a08e1e801e0600380121000d22086010976544005008080b030085890008111d2ca003080b4142038a7100001444a170423280400980001fc88009003300058882a40db4411aa01a80003000408054403cb040144485a080089c081056011a48812ac08480520001402520d849210024048230849018e0a0905a50c684c75804820520600400008150b04440b00103094a7a400900b4800481042b5004025e32a0140004a6426008247200394100c00538008043102182080861e440a08415110c05082804505440229a924481001700409215a0c0c809084809484880200100d054a40b38524027006a10204085099e213100003cb0a1821208201211a06b40c0003018070b2003001a420e10090203641080200e044e3c04881488090282e064924101a8104d006041002a84222280431910a50330c06101840000042408050f49210296742000276a4c110b0220a141b0e00060389860180010002c10c154546400551410459024c202202051048a20401154040981904f205502810c480cad54240a0050680810407050112201c0020aaac2415546500014009840888129613404900251114a0a008e80018cce2022413900802490421003032ce0c4181009802009818810440c0809b048c046d000015c804066043401402a70b00f0e010140c008da5010010040ca1e220400112b8520420830060c362482411000203008af080c20800712a004d700034509141083901808a200b0032000809800016e6009d48c00b3a0110a1002030d84141c2000433885320c210431c201084d040c1142620110c404122886712403808101804022924412c224001080c90651015c00880ce441b800e0018200100000212100927ba83d92d0a006088b810c018803c04a08f880320120282a191020400cd812004658903560045b2080a10a2800844a29104004412881d30cc0020ac00060310c846203310452400110bc892047882500100c0800d05022801d0a2837004001006a07881414124088080540200496042c89620528900228400828b038301024b47800aa50204ae082860cba14108044840620301040d230d820d80001ab4004000a0520a404003a906900088232051842c0c1080304288010241a941a12000e00988860c10f264bc020205100220089190288811201e180a540862084811240010d222404d4e1100142886a04ca60034000540052300069c2d0400003a506020a206038368d5f663be69680e8fe96982399054e8),
      (131,101,5,2,0x22a273a784a132c03fcb37ade1a31babb,0x260c0801c0309502474c0220d06000070203000403ab0e00ac050c1065302013000680a1488b0e40016220024821360010042aca104552608c510080081c08040382010c0522400c6240080494001198c0dd104c08136019402504122040020c0b76a914804200030d02024d800008008a2d1724064298a280c0d92004c8800240231048021340e820200060ac37044204200439232920012800200328e13105850a18488380c009202404122214850110084718208040e40087983602a88018100401428c2781140004048014202a00b60ba0004981002064821600882422d640448a8d112804181200250046604804c11980080f40004a62094808381094198210108005a05f9dd820880050202c443148004c00203241911820040246020a9002108bc5e40380380440a12482a110742088788108c9508000900a0402210220d92608c041a24820ca011218c02040000c40aa1229904108851080400c508a04701549c60745010c461204ab0b210204c22218668008020951c908816000016a95080c203202628129012018b8901909300b8400008400a492219900818000614204b9040a8a3690341644021401000a00103d0421043682159010301401400541ec1020a808212202118184908004d0454c921123088203248450b60140801d48821140c8861005a506080c00181862a9419246108098c03810c04d81518490218280004114e90422148c0214620009620400a44084014213c285030c0002220004710808241d05268502852a2b12418001800818060008280959130002cd80b0040486401024c144510102420288027c0406003e60208836021c8c0910803600340004c9830098c88088600a2202400aa55b200083ca3044000004110000131669049682154430304106f00044c30805410200098802044054609192254613a340010101101880860e80d460451010102188a080471200e005186001b8114096081680041110e0480611026a4002150b8a004004e04a52240010a81000925200290c005e00800000005b205878115a303000b022380008a914a45c100d0b105c00021004049406088c8108820211dc20d0c20a020c00b023310020601481410d10901294c09102020c2a21120f48808924004512e9a012452512941280202222003242710004302b3134040c0180010106020024145111044460200384882e840c4002900a0444212a508349521059e110814100a008091408082d1e080042901a49841803940240a104282ca440724600c300280d2a018001f784080840c400a4ab820054a08a86011205882820850041080c8043000302203462007961c402000034b68146301220408409080021500448232a020a72080008d009041014e4044e110860000068064008342da0802910901020f895032008a08624062a002081481408130340800c0a40c02001449054019a86302009802e8710c02200042509102420894404115302a0e90153105012630034c4004c22508480304308f8331200714100014000008505d113502351011d491040609403104ec405285a0850080201e020c20f0804c003d810aa2249e0008940900183a042619b70000240a118082d1462130180000291043001242e27104302a328031c99218291418008084290c302508258382040181550838410634003034410005108811180820190080118881480120038fb1c200053b2e0002844d15a00842001a68004c008a2902003108420032b85120114406010180080a7281aa30064122a0505b00708a2808858884020125ad8240490623041012184a214000806404402e0348160985000304854405000241a881046920d208888700b420e403c17a92000b000081880a08000879000c0681049523318c8a8612830800218a000b92452304280000680100c14401ce4e10a0490858129601080899400104a934410240b4203c444c210423123e000a12a0862321102e0601088240623080270005442ab03084b4240d000060a09c0d2049898002469400400412500c09e1832309548004011cc28306001048e0021002c4800b0c20a2800c091125c03a082f1ac4100859804a104180044206c084304180ee00909008076a0025600900002202806401001604b10324907c42d21ae202b88080600d010125889049400e404140d2bc16041110430032004702804801100282040400c2253d170757980000482a00201ce20000ac12465712017480a7400400843104204850e4b002208031c804184d89021800e04450018c0282003a9000811040a0a0610287001082044b0d1000499420274c0281218001850800e0a42280d980c20610520a628809020d04840d021243880306005364730610a8040000041008b8800a289101088d50481624545320b9220446041003850080142c44514225055204002010f40010808c88400f0190b0000430118274661600000e0900603a0210c00061240022148225480c0c340847245000002e21a2e088045110314b00e008802641a2002069244bc0c92d400094554254008284102002411280c0c05200004802400c5602116b284288841a01606810910802a01201899c80168000091c281c000648440504c092d200104971a20c025402510402c01984823403c030c682891c81c000008040100004b3830c445c6b701c20804414a44c009483201015046a289107800851410204081c30030137002250083410040501b8b3c68068205810c05294a0a030404112209601008040074c742072220090428bb040400a08055244040250419112b001804414c4403022031740268942248805580a2e0800c0a0110000105e29640c04930844000c580a200530408da081809a98419952100010111428205409446d620a1020028162004289cb1200a00810a110170802049834340a5c011104014a003780080c0016827a420860888101c33e00223405a498809108101000000000000000000000000000000000),
      (137,20,5,2,0x1a74fc92abc21827733b90610f5524fcb97,0x1d331d020186087c0160282042021800065de41436056400902005205a01005540a08c028000450050904240246919c00485c04145d86004ca3450084450c888810620120200006620050826006050001b1aa8512084c0003180a2080a4ac40000c6018e804090212b04303000009109880a15022147364c44c0cd4782520202414910b46044082100601128141c41030c0630960702865568001000880000505a380a2266018818700200d2b7006006000216609e1a2aa941010000c5c00000001685a0011a12a300019043194058a299116008b0822092112000800880081a06111620489c0034200880a829a4868191512202405591236018010040b0c2c02748c34809436cc0f50090c4120030081040a40872262c0296605401170008425000e83028060cb100ac402740e08c88b60140005820731c826205040080203191043094c8b42020a1a1000a02000a44a845103500039806064900050c5c00aa00218800b41024041bb45e2022722208d0080008100450528180110801088430280161506912804a40190f60082220280000000e5900c5380a08840322d41888408c406004396010508a032610470930190d2404045200010316010012140584904406a006004428d6004180008320853000520604067210224b218740a2001e1420122000986504144001d0d088260014040e440418100090422846c526841034f8800d043c532022c1b0000002020024c88603094294c1082104403c5143400954c402231c4020021d0010010802911808d0260e00400908fc10105211c02099045052a2446900402c500128070410004a0010322989688013a002528343162ca00119c0400010df0001ae01300228541c9165e00124190203001020543c0f490810d038024c82c2022983004105c38100f28ac700a0822494004642308092231085980c0028891000102a0a05040304412000210400642401d4d1332002205000704b060000026c814845608001902080203b024480a50209010e226050800805171440455210081010d498109823014e4214220480c0450208b4241e0000c404a008a00c8c01a2080c230100c23480110a0800620910180a140004102ac0483108e2120156f08a09001290982a110220020200800a0c8001a06113921080129309db0190009014903b4ce005090188420321406820f00b1044020498106821656a00c0008600600088605401041c002d0ca1441840004820488280000052016c9809520880031a286040c0806702c9a40040c00a51100002502820100120e0a0808a498a9010096008380110090064348228204e10a8d002602050541ab4220527300481014040c18602062140400884c010000e98128802030520f0440048842c49540009820d60351201221000a94a24206201d0e2c08860a7008408002986aa4382242104315e20174a19300042a1008a0100000144004035406414102092934205b420113004c2c00821c100007ecd2880820bc03e818c48912cc14006098892848040602adb01c011400449104a8280c54100220e381605406208180a001207cc0020a402a002388352822461a000811014620810000182804020030e0901d5c804882620649084a729084930232089009d5c0483860020100b0c0000408231404408002c31220a5608e2002a012820019f02400280c08230150340a382200415180a0a9044910014401c06daa03010090a488c83001419a448918c0be01e820808a59bf000041c20801a19006440296d02164a482041413015601001140000000288042a100064c2974023d4610421220e12ab0ca0008108072830881a385c0230212294a800422402456035820c80015491a18890011078250602008a40cb80004019088010142302030c181014040900672502214ac1505020320058a8439020a209613004904400e0803480404a8c928808283824004020a05200004452801810012c9a073008181030a2c60008825480c9b4025000000a089020900010c1142985a001c1040150308800300308001802b53420b040c902011046007820b0142602108c0485003996e0494048004c06dc864a4008424e44302c000982a008020200220442a0c84a400482887b540242388460901aa04100014280c04482300082844009621804062180822c01898028802901180003c12168820510180902214211940620c840c9584040804255101147450180085032238404820528091206e02008204c000835109409b2000003069070005022002664595c0121300104200024110601050282a040004488a00180cd08462248086203100149220828071a8a78040e1d0410060ca2021a099200e05840849781e1502040060204c124003d3449c150a2006403ac0007d84000101cc40029a346160a52002e4009b48ca26040029000410700a40051a0100431122a505104c8201c42504041f88480104383205880c44a0084004005c2002011c60201195480161451e011042084194a14861308992002020000006c1a202651e1058000f960410b251b10a210480040c10113810540032088585c0011410530c80022402141c00228170c2692204273010302500065092608000c100358a11003002b0110490d0142400403460400025101012584c064871003260288504034e1003011881088c15a2621088280e51804d380000000a02220803784c012900a44b0543400a0610884008440040a50510040800080588222722023d16ec501204168008c2002a801d1850004930300ce0005604510a91280020280042c28202068994861044c6020080105023209c67020d000140368898838172011a804698300a060b80052108007440150334a01a3227081281040806002411848057819b61480961897201a1868100400c036244d50120224544c0b092ca0a80880216001c89023444302c48008800800244248220868803444ca28d014c6104c00062a42c4002d0b400000001c1800040414aaa2c3c8334200030030076ad8020070c08c03322280e2d050000088000000b5530a0703486301860411c140a440300420811031684494120202520f15981911936714220542808c84480000606106a42848100b8c031800011a928082280c600019082450aac6c00050300320850023300000024023040888985110805162990030dd15101d09001cc4b120121048500510000a01082815500402d02500204801350361413dd30000c2021020a03401f0830c0205c665e58b036d543de7d88cc46f9ef0aadb03468),
      (139,84,5,2,0x30ab7730c190a4be0af82daf67cf3112af3,0x30490023110183c0b002105b100e80b081580484086412092722e800050209020e9003100a22a249182810020603c002a1340006008112a20250018c12022c8cc245000d38ba6293180080a3c0ef80012080084008110d040455302003298d1040e0201490500f048848080831440050609c6449230029d48110d74060800812010802b20e04a98008510860b943896c1016810840044241018138004090831a4028820c4a8a91c1240005000a81001000b208aa50c81203416240444e844303924a108024ca2121084d440101810023020a00a010248b14fc601c82b0009200022e815620813201180100cc6c505242024000603110017712c00400088028840240117e00600820a1c00040540052a9650be60102c2482130265080028082050c5c3a081000391416380a803100102208480446440088a78020210624080d190acc08104a040605290453090031000909041ac990007108a8088aa805c96000045419004c10204700a82186082800d1025c2000260912300314429051414002214788004800601804322bc8052006a41a00241000206cd0081812fa300990a40612802402528079284a00114031110118caf08c211200c1084181200e2051098830281161161182010011304002141200658c8342804184c412874026202520c2840140a845228c90885014046240031100e2850316221495c2040125144000040c423059181451268000df0430402251086400901942042866b2002358505510d00a00447120802508424002090c291c04abe020320002a40414030104900710c401008c0880c04072418b19087c1824889091d48b824402a046a100101081e8198400238111003492ae0911400580103490802040d4a4015833424009111884d00691250c2300868888048331a204008f200095822060418801288d008a154140c00b800040004948502c21044c01100c934386180892948100a023033d820254001e0911040160018862e08a01c162ec000280084b40488a10758c08118420094553802000229002a00410680028086c1e2282840468816914032816ca0802905c2271a88180500200218824a21d00912028c48113490e8030c064040081000610160e4002c12904008b9520c26c300400017b009409e41c0d010c02108229050950c0e01d10010c4000260044b451808cc10233c0181012201c0e0800682b0281148068550234708e2004c08a0204520188108904410a00a10f4408488001c1c04e888a92310c880040308d090004001c0511f8232240a083440a160249e01d3042081205010680c0d182150228c604805440d8040500028ad309a04c02541014d344a90404010004841025154340216060804ea0010006330c410c48183048420201b003c102f50210202c14009001a04a14e8033824938410202000128291888240a15808900030406022e2221411140404e980000685023002722048c0851120f42080000825f054270040b0a000c500110004040c2ed084000340481ca138690186528aa233042600404140e005044287a580020511228210c4b13420308040020c032c3950f0112ac260b4002008b05212900012222940200101a3000542602020900f8d8824d780d003080405200054011c0c4403225d60504085640431150124098e060418c8050214a60908080093e0451004a022124821808c2e009424a02980a0121c2b0152000384109010304880149142011300068205232f400c60007d4446300215030cc8140104086800280004f821920c040d5064000082c00a01d0460803148123191001900d316a420200402044090022400980a4308a0691604908388c8b0b10c84200180360b001759400020a0626085501040000c424c20012e5041b406a8a082022123101b061a20038084217910610505601520e43841008028002019646128e2018485a3028112201980e840124342c404100284021c0610b409951002301202a2910625240889152244102109c12850832080505004602821491928140329904a2044402180369018280a30a00400d210271090051010520100023688941f5810154410c40c100a00588102c0180b480206301084a94040960c0ad81060a4020440130300038648805249886c1a570002461306800126020044108c11444000088900cb8808a78a0c2109800a201161cd020e080002908bac82000e5009138020440000021a40b004410500073db4648da00000c32000086add81928424000a013050936d1741500000011081801210002b4205260220020c8171260290114280824608010400013056a0020048a4bc47cc0c01066800b05a019109880002a02510c1530028606e20a0050c21206014004405d0c48c0804588908184018c8080212b40000124a1c399e0c0380921000004a88d26900a280247823644218d23140a04021048d20120408042810c190020404927007c0080029e22141a0040ea098080810142020e46020540d30091051248a3000390444b20409002168d00042024a804400020048118f842a343806204182a801883420329e03001011190003088519813980030000a0abd80660a608c8822500100103300a0324012350680108639e00003800aba202014430951530080890101c080500620838183088424432010784c1400891001000007090008434922042242db13828441800848243488c0930246100970c8302c029d5c1101440c30c0010028cc0082e4004a5018e604c428041a8034040802301110d040690840443410e0002401024632c305c020002121c481162104b02289024d42805070280616019ac6460600434c0a20032800092540c41807a10d3a50208c800028cc008840c49894004026044000124d2142a4218c80802d00b2905590a421806020542002042652010004f92001a01471060d421305440250e44d0a01145001081185449888020429612884212200c10004a08886005a8019799c00a004428400002009125b1590a200b6420f2070019222a0981101680c2086020e12a484625402c21041082530104582044848142103142f8441620020c2214119101a8012013001808284a02481064d90b4114200385801d4742015c0440204800005814924405045db5008044a0021c6806002aa08010500133180bc2780000132420842c6c183880c0009008880650040a1281808099aa84141403c0a010004422d210c98404442e8440a010941c000211dc4960c910006024d00a0009410404170cb8408412090580422100410008f80c010230056822000261930089644017a276400956885008b81016068a2012418014041c848007aa48241041204060086412822100000000000000000000000000000000000),
      (149,59,5,2,0x13d036bbd749d181671239a062e4baf75b02f3,0x1022044002d48b1086857020013c1021c0328020540c0110e020c470c3090044081000080f5a811246050088601924101441221008408d815e90919068004b2a800480042a1021b918004030200014978822a0811967051a44e800020806c669030c3150000234ac802812c40520040019080a84001208a060420a090d2144882cf0a0004b980005041c000008e4108010aaa6030ea4506188a91a450a0b60489412024606010000003200030860411a6d000000c4cc42120d0d0a00404140c714166640e2039004428400002440405008200c12148850240036cb20810c06920100001489d0064d610c1049092800304016528025c0808000021262010485a70c4010144b8820ea24040089019110187050c808442050143445426026a00a4896280d490d000016404008c4b410c340086004158401a150110011641c8a11116001028008462906c20112205400b0290309006618450a502854882880040235138400bbec30190051180008181820110d24104095009808eb0840048301168807018008088404d0530062040025aa410200060bc21a7a009031004a68200c8000414300884018a43e2022a3040fc1459087c2046040050100024418014d90888003122280842b441012620006490c2511d4502c1741084308218060000c123819c0821a201046082afc0009c080824083040108053006c20542842901600801287a4063329c012020910888c010700596410c08531cc25080400008e004709940e04628407a08b24d22100220210078805201810a000940794c2190000423830e8000a1a02131a43042ecd0044122000022203033368c0250800440845d808548a58401004210442928642002a221c0320093c9008440120008805089890000628bc00584a180b02a81a2440006b80d04832094d0000e5801400848c1c814496186401442014d0002103418c0c4452220c80310004e1840ca48162811018000d0846024d60605436b0080054080825284150100a04c6002008820004680600080239a0810ab5e81907303210d000005ea802970001004025000a8c910444d80254248800f08609040c803323011114600c64200005022043400805de2842821404171a8810280840111809c0088048c3082104782445202689413181442081101aa2002b01048f038aa680940444840001a045982008940030048288092150408d00a3800a011d681825038200009a41000820c04228190194338214390a5a06522a100b08839284200c4224805200308462081011e22121e486430004a08403020001b1c20188230c401009040013912030018020dc801988084102200108b00900881869e214382030400f003303a8030b00400191117ac888021300502200685e040c800245f20430051e04111ec00198801008460022308a040a012458445224042001000005205044c1213814a11b822710488624083c6020183100501025002622a01946c20436060431440008e020010011610484a02a54040045648b048800486000344c0102a500060001348021954e0405012ca0590018206201062800544e15a08084c80930a323002026005014108004436080c284295c0d0401051a086310415cc40605d1050104000ea883100205001894c0c000512163c0f009048075810808840a21165019900254c02800310410042c40419009a08814018404030c40118f2a8102c480088004d109800030535182c666320820491003412d1024410040840469d0302241210d40222c425300600001120489121d511a19345202200c20024480183018c01028314c108444608023cc04a000a8986a840061006074009942884008541a050400a1f03140005000c246290009821200938011222c0a048782122c0934084041ca0504122210600c1710b100012280381029018490c04a040e00a240004684741803042224105429c1010816481a2420f090281a224400e4800420c8004a3121800500014607c28010502c15080108a14c80170300430010ab0c8a80029019e2008311108419460a04018c060c0091200258022025164c2c455c244890244000030065211a2201584241220605cb101081004112045a416004490208263331a0c565060000c8459000080091a040aa78c40118601010c0140882c804c1011a10041046000a01952004cc0534422830880840d70090480781e34245000181948c00502004608ab80010405045d030119d410463002c504010581d4a10a18083611000841405007202006262864809908082d43915000a304021020c004d029a4050103954c200964000300052a04019160003090008906893510010152a029090434400400203880011461030361021b14c02a2320052040500460c02031e08123089047220ec42940e42419105025000004002101225110d1240281028862200310804008cc001bc4c103c50061027d1200098103d0b0022050064200889af4444c0010068600ae06600780106000e1423cb0c0880480688400220410808cc009d8200c0060244e40010480401186208c021c6c000206010829000613093c24223c404082314860025009221180210a4e08868042a25302d084e1420e614c04c0a2101820800412c800021e0520c0b5c402800e280588105424808a09006001488020cd102c0001091101480b2a8e07890406a0022ac0440821140c64148b20251120d1042086189008801c80c4401080a0408ac74101420a10a3dd0080161022050000213180314c440626600981048308780089215200d91104098a800520100400074a00abd000005842606704c0bd6a84082ce200800300b1000208802013190280405410a52080815000806b61503035120310858000c0440a340929810c390004600d82225111818c16042000594021140130c3491409c1890801400d38000594826090580eb0001122c0aa0680c290d001e8a3000048c8850080002401108049e4802601c222a002130a4a114421004010d2895080dd10811000852018b6640602220000224110059ba10612c64202c28010b860e2100004c2194f0148002840c025008f0042022004225926882f010a3103814c8710038800010085219c6508184134d00704018888448202401ca663012f0a400803404a10a15020b006500840106081208081c8001faa0831040a2c2081cc0e2418000300c208610841741a0515c45218493000232404116a1080a22460008884d9400c112000405001031021f084d141f80062a2023e128c0108806141000098020b2900c604802f2c21e8300020412ad20010230065019010880800c07008b440609001086b880c80748104125844020c0c08000c45004c061bee8010e4562010008a08950a0528510c330048604206801502244021b04a310800a04003444428dc134400440542c010d410030801618416918801013400005849580a34892802b20321511604050211080985070c0444c0488010122b8208e91404011872d0904023242000008081d200a5340106000a4849041843593005c89400004024b018408269b600120508942418020805010112000010a11004e023813334147181410100285858242119918000005b2c41030860002600400040303120241489036828512c4a88c30510b86032aa840084138800001c1050000ce90012879a08914258482821030288240010a8084c0010025011a40a009a962000054618604b31b00820000b912c50734c4082a208f49400020601000c4ec2042a10009000aa69000b04c484bc40d881080422411404124c03088050312440ad78080004081100486187118203844018150240a601c2041e40020750b0846895a0011022053d036bbd749d181671239a062e4baf75b02f2)]
    apply PowerfulCofactorCharts.singleton_grid (-1105) 3528 3252 78048 256 classes (12,47) 1625 1624 gates (by decide) (by decide) (by decide +kernel)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3697Form36

namespace FusedCofactor3697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6090760661) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3697^2) : False := by
  apply PowerfulCofactorCharts.exclude 3697 6090760661 61 [(-1105,3528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3697Form36.verified
end FusedCofactor3697

namespace FusedCofactor3761Form25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6021466559 (-2511) 2800 := by
  let classes : List (ℤ × ℤ) := [(0,1), (0,25), (7,0), (7,4), (7,16), (7,36), (12,1), (12,25), (15,4), (15,16), (16,1), (16,9), (16,25), (16,33), (28,1), (28,9), (28,25), (28,33), (31,0), (31,4), (31,16), (31,36), (39,4), (39,16)]
  refine @PowerfulCofactorCharts.empty_grid 6021466559 3234 77616 (-2511) 2800 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-2511) 2800 [(0,1), (0,9), (7,0), (7,4), (12,1), (12,9), (15,0), (15,4)] [(0,1), (1,0), (1,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x441d00a31168),
      (11,3,9,5,0x23b,0x1112101c030950088006501210245c4),
      (13,3,8,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
      (17,11,8,5,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,8,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,8,4,0x5335f,0x710008150120849080019305340120c030219028a0828020380811059221700402d00888240403614861404620414401c2a4002240898009a190a8810e84017acca0),
      (29,26,7,4,0x13d122f3,0x81a8d2484000e20840c8200e91a18e2a2d00405488f243b4122600025040d594888006210c0228401906101c26c088428b00000068a10881b21c04304c010a20184230008894d581052000322416e127889501005a2a38c2c4b80209810823800109258ac080000000),
      (31,11,7,4,0x121d47b7,0x207805800408b544a404409022988854a002a1184c102086010a1ca02424489a051201126600820030e411c0125020600899403600a9040a890346080c30c00a2284c1c600110322106b010434104c004a442a080583a1201183588002150510482034a089c401105000273488001a14e0308046ede2b848),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0x30105620148b4200408c166600520490194421280001137050804d8705082110236450504200d26404bc400500608a8008c06100304388e4800c94700740e92049046a48488109c284904d6080860b08001d9ac1400a8019d4040a002182b4202a3039100a0088028044e062a0216a0c200281015cc00a80141acdc000868308083590490a1c84089092b1049024b8170071498009388e1060043018800a8830050011e9013258021050513620442085070d90085076440000a42114c0490250033341881002168940235040600000000000),
      (43,26,7,3,0x35883a3ee53,0x4029a410882084158083a00062152e480e18028c080853002292c1022510250258008a542825c0022382c052000a41430048800554a14012063420268c240a40488a050410508004bc00296498000006a0c843114401320064060400e00730682240160cd04229c2027050004902281b00a080618915088626320004380080c304280220431892426a0c1020428800bd1852170c040a0c048802271a04e88120890910624801205213744800028961980c262830096080008502d488607014032000c25a882223001403e00819a8108400e820280616044584c020123910124072035883a3ee52),
      (47,1,7,3,0x4351b2753df,0x1ecc8400288015452706010032e82c02402011b1011841500021826214b85065c4006503902050b092081a14d0188801d12824a20420a02048962a340248e92800811001e19d004e421420c0905638024821129004140ae48c001e421305062091150c10a0973030448010c9a03a0404c20648a06220092a1c0210caf30822410407500d0d44000ea01a1a880017984112082001254380421961032450311021934074080904b981822400c41222a18216000f2109828520082815c902b1c012410889c842841812408800f0ce80680491d2500105010244b1503a25049440840d0a680c44072040a1612402832e2003280004304c429708d8808c20a865d058048040aa2938300803d990800510004351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x18011a7898040028e520840850220350485209420443881900888d20101900e603244140881061cc214699202a001082d2480045680715298020106004705d102481010b8060805444a0d21201806c041590e8908006004418928222a20c413032583001883408240023d0101aa05918200a1a10b02c0c023000c5820238a4004001bb00b4110d02822920a525280029405422c000df40014084023608221d1860d058800908123123202a4080812a026246240848008d05830c5c22083620108140017d8001a215014a000a5252824a20a0584416806ec00100128e2020d1800620181a06842c28020c4d02ac0405e20012081608c0060d2606411822a220a48c11003000848b84d4101b00c02425829115008300e8404092045d071003040200ca54700b51000925a084002a024cb14219c304088141126033804c04025888804c08e1102148250905602205081082538a00100c8f2c400c0000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-2511) 2800 3234 77616 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3761Form25

namespace FusedCofactor3761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6021466559) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3761^2) : False := by
  apply PowerfulCofactorCharts.exclude 3761 6021466559 62 [(-2511,2800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3761Form25.verified
end FusedCofactor3761

namespace FusedCofactor3769Form13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 6012942850 (-3431) 1560 := by
  let classes : List (ℤ × ℤ) := [(8,1), (8,25), (20,1), (20,25), (23,28), (23,40), (47,28), (47,40)]
  refine @PowerfulCofactorCharts.empty_grid 6012942850 3232 77568 (-3431) 1560 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-3431) 1560 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(2,1)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0x19482c),
      (7,6,9,6,0x17,0x18144890a3016),
      (11,3,9,5,0x23b,0x48109014c00220152180701091123a),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,8,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,8,4,0x5335f,0x10cb102380d2521500042dc04a858499841013520228b81c441a2018e05824a0b0495100c703888301145c2026a424cc200950b00216e4a42a011c068219627acca0),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0xb244082045241210140d05481093048019323028811888082b004ac281086038e880028203c10374024004e06021012a02a200400c6768122500d0244a00020063382540544270301086e8048014101e08071d100061408430105600954408c4400326460408498240281a0a82292090964881046de2b848),
      (37,27,7,3,0x165e211e9b,0x14343c10d00256b80425052d8d0414a60218cd0010431ae09051a46151c11670819380886815548254141c550415520b680ca615840b18943481c26400150078a970048a093005ae0073422642823418232341414162620c1620a1322167003ad006482890074a8f0054001321c096148c6810d432980b68255410551c14152095540b0880e4c0873441c54312c50483ac610400598c2032941058da5052100eb52005841e1614000000000),
      (41,6,7,3,0x1b382b50737,0x100d0c32280428216601400896700148e0b10018849b19020018a801010cd2448020f81081500b160490f4160004412514050e0302290601891902828c2021c456401042eb0008121090150868a80ce4008304600b07210401544084d306c0402940049846a440112b10c90014a0101b06590811540104270680310608013980a8b085404842408006ba104013511c20218a0a04c48c0304a2060385014524110003417849034680540840f820091259840400a8c00204c6c908c0046838940073488014033420a100a261858040000000000),
      (43,26,7,3,0x35883a3ee53,0x1a890025c06180a241098686201018c0222811c105201071607040201601145a98411445024106083b0408b04812101641a9210202aa10911c200d150b200015508a2a90040ce0820d840288400600f6980d44212086c442440421e1ad244000226364011100244088a014c381040902e4108c08294308c9044d003000a5aa06070a2410214c4b0a82a0180084025029a800158204b4930900320700439cc1000408f30220601864504c021103502b000a20027200a64122046042e18149302600a002c0f004738827000444c0e48025024c00821b43020106a64d00540b124480400000000000),
      (47,1,7,3,0x4351b2753df,0x121b43020448106014d18250101c81128d04980b4020990420a702c10c041822178c00903b88108060a434020e5900981090c01a5422c00c43d00091004a0c7403aa1680404219680220890494025454a40234c08094328053a0db08004201963303500014001a24988500a0a2306261c06f880005030001ba0938201290a881046b141021419034c44091640a00a06811850c93460800c2489e82131410208220c111213800c905420b8585282600049a22160a0190325440059470033515000122403c9940505040102159065131820a0214c8e440118159002804e024e04d44c210180515000145dc0420108421074b7002082a1474024080ea110d02104c1084e6423c0820214c58910a1800684351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x1048825004122c8a2a200086481a8200148a45244e00200c30e2814840921104a030604020360d032100e200e114404a00694000536039031805002c2041c201c682009b20891004090342412102d0824418064489820830021282404d8881019190089b304c6130000118a7178800000002f00109c01c08020466a0898844342850800c32a02b09a0300414c2241000c4a4c2074001528114a203145108220400285468a900485980043d0008005e1000cd09404a8b150a00102208451460228440a54001702192918004122194100602c86a02a61800850a161108c882b31020081c01c84007a040000008f4728c4000064319066c8804c4c04088590120a420060c20c891300c110085a04241216148100448826c8020b1c021c1021a00500c604e016500014b0029111443802380426058360201030202904424810960a38618020038125128940020ac093080022a28da2410052089052dd703303aed2),
      (59,16,6,3,0x22b62183e7b92bb,0x88c00018385c1024129040a41568002480210690b422088024632001402504014a4429007110808470413190954993010000001480282960f2071208040408ac5020151044901f204a39418500380a0340a00c0202246158090401c004ec2c6530062030a888801000a8e150406409044100442960804600210700a300059101423424e8926014600218200402c241241014901900a05841040a2720041001b8000a8309073808023004193446300836680880503a0024001153c40004a0810a309803060010c49008018c10900e44020023200a8084b24231418110c0d08089c13850126260061c58012388029a83040007c84b006a3a40401a201e02084c001816201021e0004149100d8011ad404511413c021068a09210092bb10020d3608600009034d60032028c80c103000ee0c50890848a04482a841b208901028b1144d092210504111124012930018000202dd024282403012b521070002a814120610020980312488232280100a30c560a6000040c284a4257228220010216a2288430ca0020082c1000287129708b26610218c00312021102549a015a02a214ac04a00020301820f209121800000000000000),
      (61,14,6,3,0x1713e6940a59f23b,0x143020541030a834005000402c0820040100250c28a800018b210002c34a02a900004a81202820299400008800018910830010500602200d484200000a9000208508a288e0000002180d0200a00021090c01880412030902025301022c830200608440403064100240d2a2880000c22828000b8220808a20a06400b250040000440a602888800008584a0001c0680102848408210214140020044013162010160c08802644010006102218024220000684820884080801a0705030240028788002401600004000a18a21420880a01900282044800c188040001500c0a002489040100222200401048920028180540001008c180091020a004c028088214228c280010000340120008f0a001206050702c0080810882090b0000221200c2204300040113200881834040234640110020014142042081090a0400b01c000290d080000888a03281100001005268013028228808220e8000a0a21800008a2a58120041306010110830020609a20406520204860241008c018484200028020580c2000000388a28850820004a80000210958022030050400608448c00008800014ca020a0240a900004aa02961a0004268c0000a8a185200401002081a01000500160a860415020614000000000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-3431) 1560 3232 77568 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3769Form13

namespace FusedCofactor3769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6012942850) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3769^2) : False := by
  apply PowerfulCofactorCharts.exclude 3769 6012942850 62 [(-3431,1560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3769Form13.verified
end FusedCofactor3769

namespace FusedCofactor3793Form33
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5987551648 (-1615) 3432 := by
  let classes : List (ℤ × ℤ) := [(4,17), (4,41), (7,8), (7,44), (31,8), (31,44), (40,17), (40,41)]
  refine @PowerfulCofactorCharts.empty_grid 5987551648 3226 77424 (-1615) 3432 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1615) 3432 [(4,1), (4,9), (7,8), (7,12), (8,1), (8,9), (15,8), (15,12)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x18a122450368),
      (11,3,9,5,0x23b,0x90aa48a8038489c2c6590f840e8dc4),
      (13,3,8,5,0x161b,0x121cf32014182bf46f637b17e80c1402e79824361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x194006046404382918021882450c081129124c00d00de40050105c4420810a80c0b120a41009a1105482a830af2),
      (23,12,8,4,0x5335f,0x10804200108800110048025b6da004080b5a5ac20001200600639e712abd54020102800014db36c4ce732040083f801fa00001ad5ab4e0fc1d8f0f1accccd000000),
      (29,26,7,4,0x13d122f3,0x101104240a39093250462e04a012803602400040090b0d0141001208eb50150048560065c40c6e08a073248540140a0540236c1b62015028140150926702883b1811d30035090054056b8824004140586848010001203600a402903a310526484e28121044040000000),
      (31,11,7,4,0x121d47b7,0x10ea990e21a0d469208102042c894e30221c3b418402402c811b83308c7a42ce2c2825a806a688014230000348100009010884f2e003a20100060fa24852481101005274065e8392151b664a20201401840202811050010102200085119902147400806120001c110a105506e02000650404000b00000000),
      (37,27,7,3,0x165e211e9b,0x1800008020409420940801200020000044120ca4d000004028c41100400000230200b06808022100200800802200000020340000040a00888002c182c80bc000006c220804012003000018188118044448408808810911100c408c0c00006002401008221b000001e809a0c1a00088802810000016020000002200800802004220080b068020620000010044118a01000005929824110000020002400814821481020080000c0000000000),
      (41,6,7,3,0x1b382b50737,0xbd28210c200211d46904d40e006001a8880b20d4101c2b480a04144e0011498048049000739210384aaa0488c04622c8205424040024e9192a0400448030030528c86410582084a0221c800882008543f12084c410500c313139000823a08304240701099c01cc8407012106082e208004e464618050411908247e150802088009c220290820d0413098a506006009100102a4c4b92001012150209a2310188902aa90e0424e70004900900c9440039141028096a1c04158268088ac003003815904b15c4200218420a5e8000000000000),
      (43,26,7,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
      (47,1,7,3,0x4351b2753df,0x41210020503812010c8102a085040100e488210480032258ca1c43004040c0112a182000a084e0448040040382124820292051880142d04409501a2044f88802522250a003010442243a01316a004c0860101b2027020c81b002009208242c32800c00400c80a461040188840319a0991024d98010b100303ac00024242010125d9802c01f04830404069100c48000c83210a2b21004869088c8c080028a04640a0010d0140ea100ac00c14704282415b45128503021658200240208a812c90215040478050448021830940872180a50c008440a881b08800003c0e0e21020c060446d0c41e1a1000490732482504460c7a328000500004062088ab2949004920ca8a052bd88800441ea800c7002800000000000),
      (53,21,6,3,0x12dd703303aed3,0xc2b8c04400831020a00052b141010480648406c186418806240462b508a4000240631062aa0101094026c570204060812124101034c669e04410001280c1926400a888400320d700b4018032422108d00820e834500d111200008426b04020c03284f16044099064906211401188c910d08620288807040164482001c90100068424c0c0428228500082580e150108584004401401c08803b05418846080c20c000883cd40d104220061568000b543002210418159e0880018218083108c1507e00881c0140110010d084054380d2080050a20a101819210b0004049c0020913401070088a023081844988c4014423049304c811034790a60182010eb210800024441805160b8208078842212600c0068075826001088a801324c180a400041103cb31b604041242408201020751b2014840402aa30463412000128856a110123008c130d1b010930090404146a500028200608011018ea1ad228fccfc512c)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1615) 3432 3226 77424 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3793Form33

namespace FusedCofactor3793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5987551648) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3793^2) : False := by
  apply PowerfulCofactorCharts.exclude 3793 5987551648 62 [(-1615,3432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3793Form33.verified
end FusedCofactor3793

namespace FusedCofactor3833Form32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem verified : PowerfulCofactorCharts.Empty 5945822702 (-1785) 3392 := by
  let classes : List (ℤ × ℤ) := [(17,32), (17,44), (20,23), (20,47), (32,23), (32,47), (41,32), (41,44)]
  refine @PowerfulCofactorCharts.empty_grid 5945822702 3214 77136 (-1785) 3392 classes (by decide +kernel) ?_ ?_
  · apply OMA.R_mo_191889_R1_H3_R1.cubic_classes (-1785) 3392 [(0,7), (0,15), (1,0), (1,12), (4,7), (4,15), (9,0), (9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,10,6,0x13,0xc08592),
      (7,6,9,6,0x17,0x88605a00c8e8),
      (11,3,9,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,8,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,8,5,0x1a317,0x10cc368168210059a20480081010020a652532920040408009002cd10420340b619865ce8),
      (19,2,8,4,0x30af3,0x4c449474681a240060011c0610d020142e30a0206c25421041ba0a0cf01026e22e122081220282611b200000),
      (23,12,8,4,0x5335f,0x8420402401a0202180004a7a110840204e164604008220e000495c42691430210083110005c0b144449a83002038125900054082ea908491347e0211c4381000000),
      (29,26,7,4,0x13d122f3,0x4074329481108010006281024a992a41d8093164501a88035a41400c118834505404044840960002035000000e05a7440400c180101132d038020005602000348109101011051608e41801402d6008ac051346480dc12a4ca92050a3000400844090a617012c2edd0c),
      (31,11,7,4,0x121d47b7,0x410224d212092882a0b0280483242040c4c980044620455200d4101842050c001171c020f0105002402ec210181c84540548398c008000a448160148902dcc6004008a80a901080c0e4004805d8107808280022e380c210286a401a820223102281899300241921025416050109049440820449a121d47b6),
      (37,27,7,3,0x165e211e9b,0x14053c30511244b8048705258405548683188b00900350e08151ac4051c14e10859304a0481590825451085464155a4b4808ac55c40a128604c1c0e400190059897104000b3005bc0871262640803898230241144120620c8e0081323047081ed0166800104748cd004c001381c19010a42811d51a8809692d5413150845152084d609029064c0843941c5811ac5408385600480488c60b0955010d25078900e912405061e501765e211e9a),
      (41,6,7,3,0x1b382b50737,0x7210e29a802a0761a2000880b3005a8a01b30200c2956803402282901008a21020c004f39291020118095192488a340112cc1a0060180060810190013044109004121129004008108101083495c1524110081000482dc0f08218640500002c505091836c2800a1b60c484051a000050930c2087819a0900040824412541d486084040840801004a442410048411064004c04083000c03002c99a44016288924c5480c402044a4e78001820422880404a0a205600b54a1802066c028ac0066808800a2c3702a00aca38427001b382b50736),
      (43,26,7,3,0x35883a3ee53,0x528520101669100222712084e1c328848428480019a88e020c800b0038008803b26a080d0a109300f320009400075020408150880090248201204a3007c60880208620023133002200204008014149010084104908780c0040081802502275c080814a46ba1328134989041860010c030161f30480000480902264420003011800332e000004713911a011492c2b8044c00a21f9090472c145c008306210555a4080814400a10b20825cc45486844d0512a084f81814401004920420a0a0000554982c02e1085010201c082b090c585105060c00104004611008222a80698014b4a77c5c11ac),
      (47,1,7,3,0x4351b2753df,0x16dc060200c0116515028140106c2d12440010334118911020a382611c001821c5804512180850b032281a02585908015130848a4420e00c4ad40031004ac834028a1400c09d096c0230a10090423c002c2134d0849422c00e009e48024103a61111041080931230d08410c8a2302260c227c880050108023e02106ad21028810467141c0140902684421b8802019840128d281365080042584883151031100122c075082900e90542218185302681041222160b098207400024954902b515120102085c41c01812408021d986102806985210c0a4010205d15038052424e04544ca40184407004041dd040212a42007493004200840f702c080ea21284710481080e4623d182020415891021d00204351b2753de),
      (53,21,6,3,0x12dd703303aed3,0x46300a1403189206012948060400b10303023402214122448284740014924a000a082260f0644109c4106018208e4127001800e480a0c840c084c15010483fc12080c000a9b654000c0a3120048c500c88c10020c44d4001a90958002409a440089640c7020d00b040e2c31204081230d0a0908610905060100a4940201850490810920a1d00102102002e1152100084a880ac02030100d411a00c8130058a0423a805710810a0521084a050050290842502800847500ae21028d006409802c515804060201a808a90800425443a00204204005c2824840849050c02014928040305048430848281862408102461a38106805820718134880112c81a000d484ac0011911820041889a05189002462808001536ca8001808241fe090405419081810982a093800c00724038820c030411c84113078322086800292494001510a091224142301620606046801030094a4030208c60142806312d228fccfc512c),
      (59,16,6,3,0x22b62183e7b92bb,0x44280e02103201008a2322108e8a840016644200c20080a2052001c88061211a244000040508489628428a884a8b0000040d4081a620a040b824a240640b002200504b648180181a098c19005ba400cc10006b0884288008075d0801038a506b0110139023412894c00502803100a600b000200818524c00810200b00901438a42861c02c0490210904b00004910488182108010040298610209050060b00430022184407e01b0089128258520a07808b800428801418410e20040808001b8200a14480005844080ab0212105000110202814118c000040f8b0480c0fc9200329080164fb000c0211294a5600260995b9502048940aa35020324c840144d088020088018010006828c512828105021cac841072c4313300a5800cb051e41010a21a0105529923660010580810400a20bc14901c0308c60840f8c50205c4437006209188200223c406441001c04402c5000202518c84980601981a080c800048421842450100410252212636000c8213191080c2e400040882860039305451305853800008120131044b104410b2c9c0cac48420091761a5100020c21a54082c403018003742ab400841001800000000000000)]
    apply OMA.R_mo_191889_R1_H3_R1.grid_sieve (-1785) 3392 3214 77136 256 classes gates (by decide)
    · simp only [gates, List.all_cons, List.all_nil, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end FusedCofactor3833Form32

namespace FusedCofactor3833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5945822702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3833^2) : False := by
  apply PowerfulCofactorCharts.exclude 3833 5945822702 62 [(-1785,3392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact FusedCofactor3833Form32.verified
end FusedCofactor3833

namespace PowerfulCofactorCharts.Fused
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem table3585 : choices 448 32 [3593,3617,3649,3673,3697,3761,3769,3793,3833] #[3,0,13,3,0,5,3,11,0,3,5,0,3,7,0,3,47,61,3,37,5,3,0,0,3,5,0,3,13,11,3,0] := by unfold choices; decide +kernel
theorem exclude3585to3841 {b k x y : ℕ} (lo : 3585≤k) (hi : k<3841) (primes : ∀ p∈k.primeFactors,p%8=1) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have md:=residue_eight (by omega : k≠0) primes
  have opts:=in_choices (k:=k) table3585 (by omega) (by omega) (by omega) primes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FusedCofactor3593.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3593^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6207732910^3*3593^2).trans z)) limit
  · apply FusedCofactor3617.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3617^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6180242202^3*3617^2).trans z)) limit
  · apply FusedCofactor3649.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3649^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6144057322^3*3649^2).trans z)) limit
  · apply FusedCofactor3673.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3673^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6117263888^3*3673^2).trans z)) limit
  · apply FusedCofactor3697.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3697^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6090760662^3*3697^2).trans z)) limit
  · apply FusedCofactor3761.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3761^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6021466560^3*3761^2).trans z)) limit
  · apply FusedCofactor3769.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3769^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤6012942851^3*3769^2).trans z)) limit
  · apply FusedCofactor3793.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3793^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5987551649^3*3793^2).trans z)) limit
  · apply FusedCofactor3833.excluded _ cop eq
    by_contra! bad
    have z:=Nat.mul_le_mul_right (3833^2) (Nat.pow_le_pow_left bad 3)
    exact (not_lt_of_ge ((by decide : 3088257489493360278725196965477359217≤5945822703^3*3833^2).trans z)) limit
end PowerfulCofactorCharts.Fused

open PowerfulCofactorCharts.Fused
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro b k x y lk hk pr co eq lim
  by_cases lt2561:k<2817
  · exact exclude2561to2817 (by omega) (by omega) pr co eq lim
  by_cases lt2817:k<3073
  · exact exclude2817to3073 (by omega) (by omega) pr co eq lim
  by_cases lt3073:k<3329
  · exact exclude3073to3329 (by omega) (by omega) pr co eq lim
  by_cases lt3329:k<3585
  · exact exclude3329to3585 (by omega) (by omega) pr co eq lim
  exact exclude3585to3841 (by omega) (by omega) pr co eq lim
