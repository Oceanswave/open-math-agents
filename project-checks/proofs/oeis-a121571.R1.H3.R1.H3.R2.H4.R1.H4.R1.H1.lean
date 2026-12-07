import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1

/-! The last nineteen residue classes for the count of missing sums of distinct prime fourth powers. Credit: @Oceanswave. -/


namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthChunks

def segment (w x j : ℕ) := (x >>> (j*w)) &&& (2^w-1)

theorem segment_bit {w x j i : ℕ} : (segment w x j).testBit i =
    (decide (i<w) && x.testBit (j*w+i)) := by
  simp only [segment,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  rw [Bool.and_comm]

def shiftInto (w d j : ℕ) (old : ℕ → ℕ) : ℕ :=
  if j < d/w then 0 else
    (((old (j-d/w)) <<< (d%w)) &&& (2^w-1)) |||
    (if d/w<j then ((old (j-d/w-1)) &&& (2^w-1)) >>> (w-d%w) else 0)

/-- Read at most two source words to construct a word of a shifted bitset. -/
theorem shiftInto_correct (w d x j : ℕ) (hw : 0<w) :
    shiftInto w d j (segment w x) = segment w (x <<< d) j := by
  have div := Nat.div_add_mod d w
  have rem := Nat.mod_lt d hw
  rw [mul_comm w] at div
  apply Nat.eq_of_testBit_eq
  intro i
  rw [segment_bit,Nat.testBit_shiftLeft]
  by_cases before : j<d/w
  · have skip : j*w+w ≤ (d/w)*w := by
      rw [← Nat.succ_mul];exact Nat.mul_le_mul_right w before
    simp only [shiftInto,if_pos before,Nat.zero_testBit]
    by_cases fit : i<w <;> simp [fit,show i<w → ¬d ≤ j*w+i by omega]
  · let z:=j-d/w
    have pos : d/w ≤ j := by omega
    have ji : j=z+d/w := by dsimp [z];omega
    have coord : j*w=z*w+(d/w)*w := by conv_lhs => rw [ji,Nat.add_mul]
    have width : w-d%w+d%w=w := by omega
    simp only [shiftInto,if_neg before,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
    rw [Nat.testBit_two_pow_sub_one,segment_bit]
    by_cases prev : d/w<j
    · rw [if_pos prev,Nat.testBit_shiftRight,Nat.testBit_and,segment_bit,Nat.testBit_two_pow_sub_one]
      have succ : z=z-1+1 := by dsimp [z];omega
      have prevcoord : z*w=(z-1)*w+w := by conv_lhs => rw [succ,Nat.add_mul,one_mul]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : (j-d/w)*w+(i-d%w)=j*w+i-d := by change z*w+_= _;omega
          have right : ¬w-d%w+i<w := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,left,valid,idx]
        · have idx : (j-d/w-1)*w+(w-d%w+i)=j*w+i-d := by change (z-1)*w+_= _;omega
          have right : w-d%w+i<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [carry,fit,right,valid,idx]
      · have right : ¬w-d%w+i<w := by omega
        simp [fit,right]
    · have same : j=d/w := by omega
      have zero : j-d/w=0 := by omega
      have coord0 : j*w=(d/w)*w := by rw [same]
      rw [if_neg prev,Nat.zero_testBit]
      by_cases fit : i<w
      · by_cases carry : d%w ≤ i
        · have idx : i-d%w=j*w+i-d := by omega
          have left : i-d%w<w := by omega
          have valid : d ≤ j*w+i := by omega
          simp [fit,carry,zero,idx,valid,show j*w+i-d<w by omega]
        · have invalid : ¬d ≤ j*w+i := by omega
          simp [fit,carry,invalid]
      · simp [fit]


private theorem segment_or (w x y j : ℕ) :
    segment w (x ||| y) j = segment w x j ||| segment w y j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [segment_bit,Nat.testBit_or,Nat.testBit_or,segment_bit,segment_bit]
  cases decide (t<w) <;> simp

def whole : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ds,0 => whole ds 0
  | d::ds,k+1 => whole ds (k+1) ||| (whole ds k <<< d)

def chunk (w : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],k,j => segment w (if k=0 then 1 else 0) j
  | _::ds,0,j => chunk w ds 0 j
  | d::ds,k+1,j => chunk w ds (k+1) j ||| shiftInto w d j (chunk w ds k)

theorem chunk_correct (w : ℕ) (hw : 0<w) (ds : List ℕ) (k j : ℕ) :
    chunk w ds k j=segment w (whole ds k) j := by
  induction ds generalizing k j with
  | nil => rfl
  | cons d ds ih =>
    cases k with
    | zero => exact ih _ _
    | succ k =>
      have fn : chunk w ds k=segment w (whole ds k) := funext (ih k)
      rw [chunk,whole,ih (k+1),fn,shiftInto_correct _ _ _ _ hw,segment_or]


end PrimeFourthChunks

namespace PrimeFourthFields

def pack (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => base*pack base zs+z

theorem land_fields (w a b c d : ℕ) (bfit : b<2^w) (dfit : d<2^w) :
    (2^w*a+b) &&& (2^w*c+d) = 2^w*(a &&& c)+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bd : b &&& d < 2^w := (show b &&& d≤b from Nat.and_le_left).trans_lt bfit
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bfit,
    Nat.testBit_two_pow_mul_add _ dfit,Nat.testBit_two_pow_mul_add _ bd]
  split <;> simp [Nat.testBit_and]

def stripe (w n : ℕ) : ℕ :=
  pack (2^(2*w)) (List.replicate n (2^w-1))

def combine (w n x : ℕ) : ℕ :=
  (x &&& stripe w n) + ((x &&& (2^w*stripe w n))/2^w)

/-- The masked addition can be performed on all fields of the packed natural
at once. Each output field contains the sum of its two original halves. -/
theorem combine_pairs (w : ℕ) (ps : List (ℕ×ℕ))
    (fit : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w) :
    combine w ps.length
      (pack (2^(2*w)) (ps.map (fun (a,b) => 2^w*b+a))) =
    pack (2^(2*w)) (ps.map fun (a,b) => a+b) := by
  induction ps with
  | nil => simp [combine,stripe,pack]
  | cons head ps ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨ha,hb⟩ := fit (a,b) (by simp)
    have tail : ∀ p ∈ ps, p.1<2^w ∧ p.2<2^w := fun p hp => fit p (by simp [hp])
    let A := 2^w
    let B := 2^(2*w)
    let old := pack B (ps.map fun (a,b) => A*b+a)
    let low := stripe w ps.length
    have sq : B=A*A := by dsimp [A,B];rw [two_mul,pow_add]
    have pos : 0<A := Nat.two_pow_pos w
    have bounded : A*b+a<B := by
      rw [sq]
      calc A*b+a < A*b+A := Nat.add_lt_add_left ha _
           _ = A*(b+1) := by ring
           _ ≤ A*A := Nat.mul_le_mul_left _ hb
    have lowFit : A-1 < B := by rw [sq]; exact (Nat.sub_lt pos (by decide)).trans_le (Nat.le_mul_self _)
    have highFit : A*(A-1)<B := by rw [sq];exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) pos
    have lsb : (A*b+a) &&& (A-1) = a := by
      dsimp [A];rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ha]
    have msb : (A*b+a) &&& (A*(A-1))=A*b := by
      have cat := land_fields w b a (A-1) 0 ha pos
      simp only [Nat.add_zero,Nat.and_zero] at cat
      dsimp [A] at cat ⊢
      rw [cat,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
    have out := ih tail
    change combine w ps.length old = _ at out
    change _=B*(pack B (ps.map fun (a,b) => a+b))+(a+b)
    rw [← out]
    change ((B*old+(A*b+a)) &&& (B*low+(A-1))) +
      (((B*old+(A*b+a)) &&& (A*(B*low+(A-1))))/A) =
      B*((old &&& low)+(old &&& (A*low))/A)+(a+b)
    rw [show A*(B*low+(A-1))=B*(A*low)+A*(A-1) by ring,
      land_fields (2*w) old _ low _ bounded lowFit,
      land_fields (2*w) old _ (A*low) _ bounded highFit,lsb,msb]
    have divides : A ∣ old &&& (A*low) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change (old &&& (2^w*low))%2^w=0
      rw [Nat.and_mod_two_pow,Nat.mul_mod_right,Nat.and_zero]
    obtain ⟨v,hv⟩ := divides
    rw [hv,show B*(A*v)+A*b=A*(B*v+b) by ring]
    simp only [Nat.mul_div_cancel_left _ pos]
    ring


theorem stripe_closed (w n : ℕ) : stripe w n=(2^(2*w*n)-1)/(2^w+1) := by
  let A:=2^w
  let B:=2^(2*w)
  have Apos : 0<A := Nat.two_pow_pos w
  have sq : B=A*A := by dsimp [B,A];rw [two_mul,pow_add]
  have eq : stripe w n*(A+1)+1=B^n := by
    induction n with
    | zero => simp [stripe,pack]
    | succ n ih =>
      change (B*stripe w n+(A-1))*(A+1)+1=B^(n+1)
      have small : A-1+1=A := Nat.sub_add_cancel Apos
      rw [pow_succ,← ih,sq]
      nlinarith only [small,congrArg (fun v : ℕ => v*A) small]
  rw [pow_mul]
  change stripe w n = (B^n-1)/(A+1)
  rw [← eq,Nat.add_one_sub_one,Nat.mul_div_cancel _ (by omega)]

def pairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | [a] => [(a,0)]
  | a::b::l => (a,b)::pairs l

theorem regroup (w : ℕ) (l : List ℕ) :
    pack (2^(2*w)) ((pairs l).map fun (a,b) => 2^w*b+a)=pack (2^w) l := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs,pack]
  | case3 a b l ih =>
    simp only [pairs,List.map_cons,pack,ih]
    have sq : 2^(2*w)=(2^w)*(2^w) := by rw [two_mul,pow_add]
    rw [sq];ring

theorem grouped_sum (l : List ℕ) :
    ((pairs l).map fun (a,b) => a+b).sum=l.sum := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp [pairs,ih,add_assoc]

theorem pairs_size (l : List ℕ) : (pairs l).length=(l.length+1)/2 := by
  induction l using pairs.induct with
  | case1 => rfl
  | case2 a => simp [pairs]
  | case3 a b l ih => simp only [pairs,List.length_cons,ih];omega

theorem pairs_bound {l : List ℕ} {B : ℕ} (pos : 0<B) (good : ∀ i∈l,i<B) :
    ∀ p∈pairs l, p.1<B ∧ p.2<B := by
  induction l using pairs.induct with
  | case1 => simp [pairs]
  | case2 a => simpa [pairs,pos] using good a (by simp)
  | case3 a b l ih =>
    rintro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨good a (by simp),good b (by simp)⟩
    · exact ih (fun z hz => good z (by simp [hz])) p h

/-- One broadword pass merges adjacent fields and preserves their digit sum. -/
theorem stage (w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.length=(l.length+1)/2 ∧ l'.sum=l.sum ∧
      (∀ i∈l',i<2^(2*w)) ∧
      combine w ((l.length+1)/2) (pack (2^w) l)=pack (2^(2*w)) l' := by
  let ps:=pairs l
  have fit : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := pairs_bound (Nat.two_pow_pos _) good
  refine ⟨ps.map (fun (a,b) => a+b),by simpa [ps] using pairs_size l,grouped_sum _,?_,?_⟩
  · intro i hi
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := fit (a,b) h
    change a+b<2^(2*w)
    have pow : 2≤2^w := Nat.le_self_pow (by omega) 2
    rw [two_mul,pow_add]
    have m := Nat.mul_le_mul_right (2^w) pow
    change a<2^w at ha
    change b<2^w at hb
    omega
  · rw [← pairs_size,← regroup w l]
    exact combine_pairs _ _ fit

theorem pack_mod (B : ℕ) (pos : 1<B) (l : List ℕ) :
    pack B l ≡ l.sum [MOD B-1] := by
  have one : B ≡ 1 [MOD B-1] := by
    have d : B-1 ∣ B-1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).mpr d |>.symm
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa only [pack,List.sum_cons,one_mul,add_comm a] using (one.mul ih).add_right a


def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%2::binaryDigits n (x/2)

private theorem digit_spec (n x : ℕ) (fit : x<2^n) :
    (binaryDigits n x).length=n ∧ (∀ e∈binaryDigits n x,e<2) ∧
    pack 2 (binaryDigits n x)=x ∧
    (binaryDigits n x).sum=x.bitIndices.length ∧ (binaryDigits n x).sum≤n := by
  induction n generalizing x with
  | zero =>
    have eq : x=0 := by simpa using fit
    simp [eq,binaryDigits,pack]
  | succ n ih =>
    have fit' : x/2<2^n := by rw [pow_succ] at fit;omega
    obtain ⟨len,all,packed,sum,low⟩ := ih (x/2) fit'
    simp only [binaryDigits,List.length_cons,List.mem_cons,List.sum_cons,pack]
    refine ⟨by omega,?_,by rw [packed,Nat.div_add_mod],?_,?_⟩
    · intro e he
      rcases he with rfl|h
      · omega
      · exact all _ h
    · rw [sum]
      rcases Nat.mod_two_eq_zero_or_one x with rem|rem
      · have xx : x=2*(x/2) := by omega
        rw [rem,zero_add]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul,List.length_map]
      · have xx : x=2*(x/2)+1 := by omega
        rw [rem]
        conv_rhs => rw [xx,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
        omega
    · omega

def fastCombine (w n x : ℕ) : ℕ :=
  let stripe := (2^(2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def passes : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | depth+1,w,n,x => passes depth (2*w) ((n+1)/2) (fastCombine w ((n+1)/2) x)

private theorem passes_spec (d w : ℕ) (pos : 0<w) (l : List ℕ) (good : ∀ i∈l,i<2^w) :
    ∃ l' : List ℕ, l'.sum=l.sum ∧
      passes d w l.length (pack (2^w) l) = pack (2^(2^d*w)) l' := by
  induction d generalizing w l with
  | zero => exact ⟨l,rfl,by simp [passes]⟩
  | succ d ih =>
    obtain ⟨next,len,total,ok,packed⟩ := stage w pos l good
    rw [passes]
    have eq (n x : ℕ) : fastCombine w n x=combine w n x := by
      simp only [fastCombine,combine,stripe_closed]
    rw [eq,packed,← len]
    obtain ⟨fin,sum,eval⟩ := ih (2*w) (by omega) next ok
    exact ⟨fin,sum.trans total,by rw [eval,pow_succ];congr 2 <;> ring⟩

/-- Five broadword passes leave 32-bit counts in 32-bit fields. Reduction
modulo 2^32-1 then sums those fields exactly when the input fits below the
modulus in bit length. -/
theorem fast_population (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    passes 5 1 n x % 4294967295=x.bitIndices.length := by
  let l:=binaryDigits n x
  obtain ⟨ln,ok,packed,sum,low⟩ := digit_spec n x fit
  obtain ⟨out,s,acc⟩ := passes_spec 5 1 (by decide) l ok
  have eql : passes 5 1 n x =pack 4294967296 out := by
    change (binaryDigits n x).length=n at ln
    dsimp only [l] at acc
    rwa [ln,pow_one,packed] at acc
  have modv := pack_mod 4294967296 (by decide) out
  change pack 4294967296 out % 4294967295 = out.sum % 4294967295 at modv
  rw [eql,modv,s,Nat.mod_eq_of_lt (low.trans_lt cap),sum]

end PrimeFourthFields

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B ps k).testBit i=(whole (ps.map fun p => p^4/240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows,List.map_cons,whole,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi,ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i<B+1 by omega]

theorem row_reverse (B : ℕ) (k i : ℕ) (hi : i≤B) :
    (rows B primes k).testBit i=(rows B primes.reverse k).testBit i := by
  have nd : primes.Nodup := sort_nodup _ _
  apply Bool.eq_iff_iff.mpr
  rw [row_spec B _ nd k i hi,row_spec B _ (List.nodup_reverse.mpr nd) k i hi]
  simp

def weights := primes.reverse.map (fun p => p^4/240)

end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
open scoped Classical

theorem discard_large (w j k : ℕ) (heavy light : List ℕ)
    (skip : ∀ d∈heavy, j<d/w) :
    chunk w (heavy++light) k j=chunk w light k j := by
  induction heavy generalizing k with
  | nil => rfl
  | cons d ds ih =>
    have rest : ∀ e∈ds, j<e/w := fun e he => skip e (List.mem_cons_of_mem _ he)
    have first := skip d List.mem_cons_self
    cases k with
    | zero => exact ih _ rest
    | succ k => simpa only [List.cons_append,chunk,shiftInto,if_pos first,Nat.or_zero] using ih (k+1) rest

end PrimeFourthBand

namespace PrimeFourthWide

/-- The kernel's binary shift can build the full cutoff mask directly. -/
def widePow (n : ℕ) : ℕ := 1 <<< n

theorem widePow_eq (n : ℕ) : widePow n=2^n := by simp [widePow,Nat.shiftLeft_eq]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthFields

def wideShift (x n : ℕ) : ℕ := x <<< n

theorem wideShift_eq (x n : ℕ) : wideShift x n=x <<< n := rfl

def clipped (mask d x : ℕ) := (wideShift x d) &&& mask

def accumulate (mask d : ℕ) (old : List ℕ) :=
  List.zipWith (fun self prev => self ||| clipped mask d prev) old (0::old)

def tableWide (b K : ℕ) (ds : List ℕ) : List ℕ :=
  ds.foldr (accumulate (widePow b-1)) (1::List.replicate K 0)

def broad (w n x : ℕ) : ℕ :=
  let stripe := (widePow (2*w*n)-1)/(2^w+1)
  (x &&& stripe) + ((x &&& (2^w*stripe))/2^w)

def stages : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,n,x => stages d (2*w) ((n+1)/2) (broad w ((n+1)/2) x)

theorem stages_eq (d w n x : ℕ) : stages d w n x=passes d w n x := by
  induction d generalizing w n x with
  | zero => rfl
  | succ d ih => simp only [stages,passes,ih,broad,fastCombine,widePow_eq]

def ones (n x : ℕ) := stages 5 1 n x % 4294967295

theorem ones_eq (n x : ℕ) (fit : x<2^n) (cap : n<4294967295) :
    ones n x=x.bitIndices.length := by
  rw [ones,stages_eq,fast_population n x fit cap]

end PrimeFourthWide

namespace PrimeFourthWide
open PrimeFourthChunks PrimeFourthBand

private theorem size_acc (mask d : ℕ) (old : List ℕ) :
    (accumulate mask d old).length=old.length := by simp [accumulate]

theorem size_table (b K : ℕ) (ds : List ℕ) : (tableWide b K ds).length=K+1 := by
  induction ds with
  | nil => simp [tableWide]
  | cons d ds ih => exact (size_acc _ _ _).trans ih

private theorem lookup_zero {mask d : ℕ} (old : List ℕ) (pos : 0<old.length) :
    (accumulate mask d old)[0]?.getD 0=old[0]?.getD 0 := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos]
  simp [accumulate,List.getElem_zipWith,clipped,wideShift_eq]

private theorem lookup_succ {mask d k : ℕ} (old : List ℕ) (pos : k+1<old.length) :
    (accumulate mask d old)[k+1]?.getD 0=
    old[k+1]?.getD 0 ||| clipped mask d (old[k]?.getD 0) := by
  rw [List.getElem?_eq_getElem (by simpa [size_acc] using pos),List.getElem?_eq_getElem pos,
    List.getElem?_eq_getElem (by omega)]
  simp [accumulate,List.getElem_zipWith]

private theorem extend (b d x y : ℕ) :
    segment b (x ||| (y <<< d)) 0 =
      segment b x 0 ||| clipped (widePow b-1) d (segment b y 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [segment_bit,Nat.testBit_or,clipped,wideShift_eq,Nat.testBit_and,
    widePow_eq,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,zero_mul,zero_add]
  by_cases fit : i<b
  · have lower : i-d<b := by omega
    simp [fit,lower]
  · simp [fit]

theorem table_correct (b K : ℕ) (ds : List ℕ) (hb : 0<b) {k : ℕ} (hk : k≤K) :
    (tableWide b K ds)[k]?.getD 0=segment b (whole ds k) 0 := by
  induction ds generalizing k with
  | nil =>
    cases k with
    | zero => simp [tableWide,whole,PrimeFourthChunks.segment,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (Nat.one_lt_two_pow hb.ne')]
    | succ k =>
      have below : k<K := by omega
      simp [tableWide,whole,PrimeFourthChunks.segment,List.getElem?_replicate,below]
  | cons d ds ih =>
    change (accumulate (widePow b-1) d (tableWide b K ds))[k]?.getD 0=_
    cases k with
    | zero =>
      rw [lookup_zero (tableWide b K ds) (by rw [size_table];omega),whole]
      exact ih (by omega)
    | succ k =>
      rw [lookup_succ _ (by rw [size_table];omega),ih hk,ih (k:=k) (by omega),whole,extend]

end PrimeFourthWide

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset

def primeList : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]


theorem nd_primes : primeList.Nodup := by decide +kernel
theorem sorted_primes : primeList.Pairwise (·≤·) := by decide +kernel
theorem upper_primes : ∀ x∈primeList, x≤763 := by decide +kernel
end PrimeFourthBand

namespace PrimeFourthBand
theorem piece0 : ∀ j : Fin 32, (7 ≤ 0+j.val ∧ (0+j.val).Prime) ↔ 0+j.val∈primeList := by decide +kernel
theorem piece32 : ∀ j : Fin 32, (7 ≤ 32+j.val ∧ (32+j.val).Prime) ↔ 32+j.val∈primeList := by decide +kernel
theorem piece64 : ∀ j : Fin 32, (7 ≤ 64+j.val ∧ (64+j.val).Prime) ↔ 64+j.val∈primeList := by decide +kernel
theorem piece96 : ∀ j : Fin 32, (7 ≤ 96+j.val ∧ (96+j.val).Prime) ↔ 96+j.val∈primeList := by decide +kernel
theorem piece128 : ∀ j : Fin 32, (7 ≤ 128+j.val ∧ (128+j.val).Prime) ↔ 128+j.val∈primeList := by decide +kernel
theorem piece160 : ∀ j : Fin 32, (7 ≤ 160+j.val ∧ (160+j.val).Prime) ↔ 160+j.val∈primeList := by decide +kernel
theorem piece192 : ∀ j : Fin 32, (7 ≤ 192+j.val ∧ (192+j.val).Prime) ↔ 192+j.val∈primeList := by decide +kernel
theorem piece224 : ∀ j : Fin 32, (7 ≤ 224+j.val ∧ (224+j.val).Prime) ↔ 224+j.val∈primeList := by decide +kernel
theorem piece256 : ∀ j : Fin 32, (7 ≤ 256+j.val ∧ (256+j.val).Prime) ↔ 256+j.val∈primeList := by decide +kernel
theorem piece288 : ∀ j : Fin 32, (7 ≤ 288+j.val ∧ (288+j.val).Prime) ↔ 288+j.val∈primeList := by decide +kernel
theorem piece320 : ∀ j : Fin 32, (7 ≤ 320+j.val ∧ (320+j.val).Prime) ↔ 320+j.val∈primeList := by decide +kernel
theorem piece352 : ∀ j : Fin 32, (7 ≤ 352+j.val ∧ (352+j.val).Prime) ↔ 352+j.val∈primeList := by decide +kernel
theorem piece384 : ∀ j : Fin 32, (7 ≤ 384+j.val ∧ (384+j.val).Prime) ↔ 384+j.val∈primeList := by decide +kernel
theorem piece416 : ∀ j : Fin 32, (7 ≤ 416+j.val ∧ (416+j.val).Prime) ↔ 416+j.val∈primeList := by decide +kernel
theorem piece448 : ∀ j : Fin 32, (7 ≤ 448+j.val ∧ (448+j.val).Prime) ↔ 448+j.val∈primeList := by decide +kernel
theorem piece480 : ∀ j : Fin 32, (7 ≤ 480+j.val ∧ (480+j.val).Prime) ↔ 480+j.val∈primeList := by decide +kernel
theorem piece512 : ∀ j : Fin 32, (7 ≤ 512+j.val ∧ (512+j.val).Prime) ↔ 512+j.val∈primeList := by decide +kernel
theorem piece544 : ∀ j : Fin 32, (7 ≤ 544+j.val ∧ (544+j.val).Prime) ↔ 544+j.val∈primeList := by decide +kernel
theorem piece576 : ∀ j : Fin 32, (7 ≤ 576+j.val ∧ (576+j.val).Prime) ↔ 576+j.val∈primeList := by decide +kernel
theorem piece608 : ∀ j : Fin 32, (7 ≤ 608+j.val ∧ (608+j.val).Prime) ↔ 608+j.val∈primeList := by decide +kernel
theorem piece640 : ∀ j : Fin 32, (7 ≤ 640+j.val ∧ (640+j.val).Prime) ↔ 640+j.val∈primeList := by decide +kernel
theorem piece672 : ∀ j : Fin 32, (7 ≤ 672+j.val ∧ (672+j.val).Prime) ↔ 672+j.val∈primeList := by decide +kernel
theorem piece704 : ∀ j : Fin 32, (7 ≤ 704+j.val ∧ (704+j.val).Prime) ↔ 704+j.val∈primeList := by decide +kernel
theorem piece736 : ∀ j : Fin 28, (7 ≤ 736+j.val ∧ (736+j.val).Prime) ↔ 736+j.val∈primeList := by decide +kernel
theorem prime_table (i : Fin 764) : (7 ≤ i.val ∧ i.val.Prime) ↔ i.val∈primeList := by
  by_cases h0 : i.val<32
  · have e := piece0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using e
  by_cases h32 : i.val<64
  · have e := piece32 ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using e
  by_cases h64 : i.val<96
  · have e := piece64 ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using e
  by_cases h96 : i.val<128
  · have e := piece96 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using e
  by_cases h128 : i.val<160
  · have e := piece128 ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using e
  by_cases h160 : i.val<192
  · have e := piece160 ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using e
  by_cases h192 : i.val<224
  · have e := piece192 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using e
  by_cases h224 : i.val<256
  · have e := piece224 ⟨i.val-224,by omega⟩
    simpa only [show 224+(i.val-224)=i.val by omega] using e
  by_cases h256 : i.val<288
  · have e := piece256 ⟨i.val-256,by omega⟩
    simpa only [show 256+(i.val-256)=i.val by omega] using e
  by_cases h288 : i.val<320
  · have e := piece288 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using e
  by_cases h320 : i.val<352
  · have e := piece320 ⟨i.val-320,by omega⟩
    simpa only [show 320+(i.val-320)=i.val by omega] using e
  by_cases h352 : i.val<384
  · have e := piece352 ⟨i.val-352,by omega⟩
    simpa only [show 352+(i.val-352)=i.val by omega] using e
  by_cases h384 : i.val<416
  · have e := piece384 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using e
  by_cases h416 : i.val<448
  · have e := piece416 ⟨i.val-416,by omega⟩
    simpa only [show 416+(i.val-416)=i.val by omega] using e
  by_cases h448 : i.val<480
  · have e := piece448 ⟨i.val-448,by omega⟩
    simpa only [show 448+(i.val-448)=i.val by omega] using e
  by_cases h480 : i.val<512
  · have e := piece480 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using e
  by_cases h512 : i.val<544
  · have e := piece512 ⟨i.val-512,by omega⟩
    simpa only [show 512+(i.val-512)=i.val by omega] using e
  by_cases h544 : i.val<576
  · have e := piece544 ⟨i.val-544,by omega⟩
    simpa only [show 544+(i.val-544)=i.val by omega] using e
  by_cases h576 : i.val<608
  · have e := piece576 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using e
  by_cases h608 : i.val<640
  · have e := piece608 ⟨i.val-608,by omega⟩
    simpa only [show 608+(i.val-608)=i.val by omega] using e
  by_cases h640 : i.val<672
  · have e := piece640 ⟨i.val-640,by omega⟩
    simpa only [show 640+(i.val-640)=i.val by omega] using e
  by_cases h672 : i.val<704
  · have e := piece672 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using e
  by_cases h704 : i.val<736
  · have e := piece704 ⟨i.val-704,by omega⟩
    simpa only [show 704+(i.val-704)=i.val by omega] using e
  have e := piece736 ⟨i.val-736,by omega⟩
  simpa only [show 736+(i.val-736)=i.val by omega] using e
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primeSet_eq : ((Icc 7 763).filter Nat.Prime)=primeList.toFinset := by
  ext i
  simp only [mem_filter,mem_Icc,List.mem_toFinset]
  by_cases hi : i<764
  · have e := prime_table ⟨i,hi⟩
    change (7 ≤ i ∧ i.Prime) ↔ i∈primeList at e
    have top : i≤763 := by omega
    tauto
  · constructor
    · rintro ⟨⟨_,le⟩,_⟩;omega
    · intro h;have := upper_primes i h;omega
end PrimeFourthBand

namespace PrimeFourthBand
open PrimeFourthRows PrimeFourthChunks PrimeFourthFields Finset
theorem primes_explicit : primes=primeList :=
  (congrArg (fun S : Finset ℕ => S.sort (·≤·)) primeSet_eq).trans
    ((List.toFinset_sort (·≤·) nd_primes).mpr sorted_primes)

end PrimeFourthBand

namespace PrimeFourthCover
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 32000000 8 seedList)[8]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
def seed_check :
    (seedWord >>> 15976560) &&& ((1 <<< 16023440)-1)=((1 <<< 16023440)-1) := by decide +kernel

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem seed_reach (q : ℕ) (lo : 15976560≤q) (hi : q≤31999999) :
    ∃ T ⊆ seedPrimes.toFinset, T.card=8 ∧ ∑ p ∈ T, W p=q := by
  have bit := ones_on seed_check lo (by omega)
  have word : seedWord=segment 32000000 (whole seedList 8) 0 :=
    table_correct _ _ _ (by decide) (by decide)
  rw [word,segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole 32000000 seedPrimes 8 q (by omega)
  apply (row_spec 32000000 seedPrimes (by decide +kernel) 8 q (by omega)).mp
  rw [raw]
  have ew : W=(fun p : ℕ => p^4/240) := rfl
  simpa only [seedList,ew,zero_mul,zero_add] using wb

def seedSet := seedPrimes.toFinset

theorem seed_complement (q : ℕ) (lo : 142836280≤q) (hi : q≤158859719) :
    ∃ T ⊆ seedSet, T.card=44 ∧ ∑ p ∈ T, W p=q := by
  have total : ∑ p ∈ seedSet, W p=174836279 := by decide +kernel
  have count : seedSet.card=52 := by decide +kernel
  obtain ⟨s,sub,card,sum⟩ := seed_reach (174836279-q) (by omega) (by omega)
  change s⊆seedSet at sub
  have e := Finset.sum_sdiff sub (f:=W)
  rw [total,sum] at e
  exact ⟨seedSet \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset sub,count,card],by omega⟩

end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

private theorem seed_sub : seedSet⊆primes.toFinset := by
  rw [primes_explicit]
  decide +kernel

def legit (k z : ℕ) (ps : List ℕ) : Bool :=
  let F:=ps.toFinset
  decide (44+F.card=k ∧ (∑ p ∈ F, W p)=z ∧ Disjoint seedSet F ∧ F⊆primeList.toFinset)

private theorem shift_seed {k z : ℕ} {ps : List ℕ} (ok : legit k z ps=true)
    (q : ℕ) (low : z+142836280≤q) (high : q≤z+158859719) : Reach k q := by
  let F:=ps.toFinset
  obtain ⟨size,weight,disj,subset⟩ := of_decide_eq_true ok
  obtain ⟨T,sub,card,sum⟩ := seed_complement (q-z) (by omega) (by omega)
  have d : Disjoint T F := disj.mono_left sub
  have subs : F⊆primes.toFinset := by rw [primes_explicit];exact subset
  refine ⟨T∪F,Finset.union_subset (sub.trans seed_sub) subs,?_,?_⟩
  · rw [Finset.card_union_of_disjoint d,card];exact size
  · rw [Finset.sum_union d,sum,weight];omega

def chain (k last atQ : ℕ) : List (ℕ×List ℕ) → Bool
  | [] => decide (last<atQ)
  | (z,ps)::xs =>
    legit k z ps && decide (z+142836280≤atQ ∧ atQ≤z+158859719) &&
      chain k last (z+158859720) xs

theorem all_reach {k last start : ℕ} (xs : List (ℕ×List ℕ)) (ok : chain k last start xs=true)
    (q : ℕ) (lo : start≤q) (hi : q≤last) : Reach k q := by
  induction xs generalizing start with
  | nil =>
    have e := of_decide_eq_true ok
    omega
  | cons a xs ih =>
    obtain ⟨z,ps⟩ := a
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨good,range⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨low,_⟩ := of_decide_eq_true range
    by_cases cap : q≤z+158859719
    · exact shift_seed good _ (by omega) cap
    · exact ih rest (by omega)

theorem rep_of_reach (r q : ℕ) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752)
    (reaches : Reach (r-97) q) : OMA.S_oeis_a121571.Rep (240*q+r) := by
  apply (special_rows r q hr lim).mpr
  apply Or.inl
  exact (row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reaches

end PrimeFourthCover






namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

end PrimeFourthCover

namespace PrimeFourthWindows

def trim (x c : ℕ) : ℕ := if x >>> c=0 then x else x &&& ((1 <<< c)-1)

def value (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else (trim a c ||| (if c≤d then 0 else (trim b (c-d)) <<< d))

def applyCells : List (ℕ×ℕ) → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

def finalRow (steps : List (List (ℕ×ℕ))) :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

end PrimeFourthWindows

namespace PrimeFourthWindows

theorem trim_bit (x c i : ℕ) : (trim x c).testBit i=(decide (i<c) && x.testBit i) := by
  by_cases short : x >>> c=0
  · rw [trim,if_pos short]
    by_cases fit : i<c
    · simp [fit]
    · have eq : (x >>> c).testBit (i-c)=x.testBit i := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short,Nat.zero_testBit] at eq
      simp [fit,eq.symm]
  · rw [trim,if_neg short,Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem value_bit (c d a b i : ℕ) (hi : i<c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i-d))) := by
  have pos : c≠0 := by omega
  rw [value,if_neg pos,Nat.testBit_or,trim_bit]
  by_cases out : c≤d
  · simp [out,hi,show ¬d ≤ i by omega]
  · rw [if_neg out,Nat.testBit_shiftLeft,trim_bit]
    by_cases under : d ≤ i
    · simp [hi,under,show i-d<c-d by omega]
    · simp [hi,under]

def field (xs : List ℕ) (k : ℕ) := xs[k]?.getD 0

theorem field_head (xs : List ℕ) : field xs 0=xs.headD 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k=field xs (k+1) := by cases xs <;> rfl

theorem size_cells (cs : List (ℕ×ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length=cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c,d⟩;simp [applyCells,ih]

theorem cell_index (cs : List (ℕ×ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k<cs.length) :
    field (applyCells cs old lower) k=
      value (cs[k].1) (cs[k].2) (field old k) (if k=0 then lower else field old (k-1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c,d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k=_
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ,field_tail,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
      cases k <;> simp [field_head]

end PrimeFourthWindows

namespace PrimeFourthWindows

abbrev Shape := List (ℕ×ℕ)
def slot (cs : Shape) (k : ℕ) := cs[k]?.getD (0,0)

def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n:=cs.length) fun k =>
    field old k.val ||| ((if k.val=0 then 0 else field old (k.val-1)) <<< (cs[k].2))

def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c,d) := slot cs k
    decide ((k≥old.length ∨ c≤(slot old k).1) ∧
       (k=0 ∨ k-1≥old.length ∨ c≤d+(slot old (k-1)).1))

structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length=shape.length
  asize : actual.length=shape.length
  bits : ∀ k i, k<shape.length → i<(slot shape k).1 →
    (field packed k).testBit i=(field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k≥ss.length ∨ i<(slot ss k).1) :
    (field xs k).testBit i=(field ys k).testBit i := by
  rcases within with out|inside
  · rw [field,field,List.getElem?_eq_none (by have := ok.psize;omega),List.getElem?_eq_none (by have := ok.asize;omega)]
  · by_cases yes : k<ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]?=none := List.getElem?_eq_none (by have := ok.psize;omega)
      have b : ys[k]?=none := List.getElem?_eq_none (by have := ok.asize;omega)
      simp [field,a,b]

theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs=true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _,by simp [fullStep],?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k≥old.length ∨ (slot cs k).1≤(slot old k).1) ∧
    (k=0 ∨ k-1≥old.length ∨ (slot cs k).1≤(slot cs k).2+(slot old (k-1)).1) at rule
  have here : slot cs k=cs[k] := by simp [slot,List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk,value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k=0 then 0 else field ys (k-1)) <<< cs[k].2) := by
    have idx : k<(fullStep cs ys).length := by simpa only [fullStep,List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0)=_
    rw [List.getElem?_eq_getElem idx]
    simp only [Option.getD_some,fullStep,List.getElem_ofFn]
    rfl
  rw [wide,Nat.testBit_or,Nat.testBit_shiftLeft,arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k=0
    · simp [zero]
    · have good : k-1≥old.length ∨ i-cs[k].2<(slot old (k-1)).1 := by omega
      simp only [zero,if_false,arbitrary ok _ _ good]
  · simp [use]

end PrimeFourthWindows

namespace PrimeFourthWindows

def validChain : Shape → List Shape → Bool
  | _,[] => true
  | old,cs::tail => safe old cs && validChain cs tail

def terminal : Shape → List Shape → Shape
  | old,[] => old
  | _,cs::tail => terminal cs tail

theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps=true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next,rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard,0)] steps=true) {T i : ℕ}
    (present : T<(terminal [(guard,0)] steps).length)
    (lim : i<(slot (terminal [(guard,0)] steps) T).1) :
    (field (finalRow steps) T).testBit i=
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) T).testBit i := by
  have initial : Accurate [(guard,0)] [1] [1] := ⟨rfl,rfl,by intros;rfl⟩
  exact (verified_chain initial steps checks).bits _ _ present lim

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length≤k) : field xs k=0 := by
  simp [field,List.getElem?_eq_none out]

theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length=cs.length := List.length_ofFn

theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k<cs.length) :
    field (fullStep cs old) k=field old k ||| ((if k=0 then 0 else field old (k-1)) <<< cs[k].2) := by
  have idx : k<(fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0)=_
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep,Option.getD_some,List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length=min (old+1) (K+1)) &&
  (List.range (cs.length-1)).all fun j => decide (base j+d=base (j+1)+(slot cs (j+1)).2)

theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k≤K, whole ds k=field ys k <<< base k)
    (ok : aligned K base d ys.length cs=true) (k : ℕ) (hk : k≤K) :
    whole (d::ds) k=field (fullStep cs ys) k <<< base k := by
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length=min (ys.length+1) (K+1) := of_decide_eq_true len
  by_cases has : k<cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole,inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k+d=base (k+1)+cs[k+1].2 := by simpa [slot,List.getElem?_eq_getElem has] using t
      rw [whole,inv _ hk,inv _ (by omega),Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,double_shift,e,add_comm (base (k+1))]
  · have far : ys.length<k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size];omega),Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole,inv _ hk,inv k (by omega),field_out ys k (by omega),field_out ys (k+1) (by omega)]
      simp

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks

def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _,[],[] => true
  | n,d::ds,cs::steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _,_,_ => false

theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k≤K, whole old k=field ys k <<< base k)
    (ok : compatible K base ys.length ds steps=true) :
    ∀ k≤K, whole (ds.reverse++old) k=
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons] using rest

theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps=true)
    (k : ℕ) (hk : k≤K) :
    whole ds.reverse k=field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j≤K) : whole [] j=field [1] j <<< base j := by
    cases j with
    | zero => simp [whole,field,at0]
    | succ j => simp [whole,field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

theorem final_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k i : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (width : i<(slot (terminal [(guard,0)] steps) k).1) :
    (whole ds.reverse k).testBit (base k+i) = (field (finalRow steps) k).testBit i := by
  rw [all_raw K base at0 ds steps ok k hk,Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
  exact (output_bits guard steps valid present width).symm

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthChunks PrimeFourthWide PrimeFourthRows PrimeFourthBand Finset
open scoped Classical

def marked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=finalRow steps
  ((field out (r-97) <<< base (r-97)) ||| (field out (r-81) <<< base (r-81)) |||
    (field out (r-145) <<< (base (r-145)+2))) &&& ((1 <<< b)-1)

theorem shifted_bit (K : ℕ) (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (steps : List Shape)
    (ok : compatible K base 1 ds steps=true) (guard : ℕ)
    (valid : validChain [(guard,0)] steps=true) {k q b h : ℕ} (hk : k≤K)
    (present : k<(terminal [(guard,0)] steps).length)
    (cap : b ≤ base k+h+(slot (terminal [(guard,0)] steps) k).1) (lo : q<b) :
    ((whole ds.reverse k) <<< h).testBit q =
      (field (finalRow steps) k <<< (base k+h)).testBit q := by
  rw [all_raw K base at0 ds steps ok k hk]
  have join (x : ℕ) : (x <<< base k) <<< h=x <<< (base k+h) := by
    simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]
  rw [join,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases enough : base k+h≤q
  · simp only [decide_eq_true enough,Bool.true_and]
    exact (output_bits guard steps valid present (by omega)).symm
  · simp [enough]

def ready (K guard b r : ℕ) (base : ℕ → ℕ) (steps : List Shape) : Bool :=
  [(r-97,0),(r-81,0),(r-145,2)].all fun (k,h) =>
    decide (k≤K ∧ k<(terminal [(guard,0)] steps).length ∧
      b≤base k+h+(slot (terminal [(guard,0)] steps) k).1)

theorem bit_matches (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true)
    (q : ℕ) (hq : q<b) (hr : 145≤r ∧ r≤152) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔ (marked b steps base r).testBit q=true := by
  have conv (k h : ℕ) (mem : (k,h)∈[(r-97,0),(r-81,0),(r-145,2)]) :
      ((whole ds.reverse k) <<< h).testBit q=(field (finalRow steps) k <<< (base k+h)).testBit q := by
    obtain ⟨yes,present,cap⟩ := of_decide_eq_true (List.all_eq_true.mp wanted _ mem)
    exact shifted_bit K base at0 ds steps check guard valid yes present cap hq
  have a := conv (r-97) 0 (by simp)
  have c := conv (r-81) 0 (by simp)
  have d := conv (r-145) 2 (by simp)
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at a c
  have row (k i : ℕ) (le : i≤340250525752/240) :
      (rows (340250525752/240) primes k).testBit i=(whole ds.reverse k).testBit i := calc
    _ = _ := row_reverse _ k i le
    _ = (whole weights k).testBit i := rows_whole _ _ k i le
    _ = _ := congrArg (fun l => (whole l k).testBit i) same
  rw [special_rows _ _ hr lim,row _ _ (by omega),row _ _ (by omega),row _ _ (by omega)]
  rw [marked,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true,Nat.testBit_or,Nat.testBit_or,←a,←c,←d,Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [or_assoc]

theorem counted_below (K guard b r : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (steps : List Shape)
    (check : compatible K base 1 ds steps=true) (valid : validChain [(guard,0)] steps=true)
    (wanted : ready K guard b r base steps=true) (hr : 145≤r ∧ r≤152)
    (maxb : 240*b+r≤340250525752) :
    ((range b).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card=
    b-ones b (marked b steps base r) := by
  let z:=marked b steps base r
  have fit : z<2^b := by
    dsimp [z,marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have number : ((range b).filter (fun q => OMA.S_oeis_a121571.Rep (240*q+r))).card=z.bitIndices.length := by
    rw [←List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=z))]
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    by_cases lo : i<b
    · simpa only [lo,true_and] using bit_matches K guard b r base at0 ds same steps check valid wanted i lo hr (by omega)
    · simp only [lo,false_and,false_iff, Bool.not_eq_true]
      dsimp only [z,marked]
      rw [Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]
      simp [lo]
  have cnt := (range b).card_filter_add_card_filter_not (fun q => OMA.S_oeis_a121571.Rep (240*q+r))
  rw [card_range,number,←ones_eq b z fit (by omega)] at cnt
  change _=b-ones b z
  omega

end PrimeFourthWindows

namespace PrimeFourthWindows
open PrimeFourthWide

def capWord (x c : ℕ) : ℕ := if x >>> c=0 then x else x % (1 <<< c)

theorem capWord_eq (x c : ℕ) : capWord x c=trim x c := by
  simp only [capWord,trim,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def unionWord (a b : ℕ) : ℕ := if a=0 then b else if b=0 then a else a ||| b

theorem unionWord_eq (a b : ℕ) : unionWord a b=a ||| b := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [unionWord,ha,hb]

def cellWord (c d a b : ℕ) : ℕ :=
  if c=0 then 0 else if c≤d || b=0 then capWord a c else
    unionWord (capWord a c) ((capWord b (c-d)) <<< d)

theorem cellWord_eq (c d a b : ℕ) : cellWord c d a b=value c d a b := by
  by_cases z : c=0
  · simp [cellWord,value,z]
  by_cases large : c≤d
  · simp [cellWord,value,z,large,capWord_eq]
  by_cases empty : b=0
  · simp [cellWord,value,z,large,empty,capWord_eq,trim]
  · simp [cellWord,value,z,large,empty,capWord_eq,unionWord_eq]

def cellsWord : Shape → List ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (c,d)::cs,old,lower =>
    cellWord c d (old.headD 0) lower :: cellsWord cs old.tail (old.headD 0)

theorem cellsWord_eq (cs : Shape) (old : List ℕ) (lower : ℕ) :
    cellsWord cs old lower=applyCells cs old lower := by
  induction cs generalizing lower old with
  | nil => rfl
  | cons a as ih => simp [cellsWord,applyCells,cellWord_eq,ih]

def fastRow (steps : List Shape) := steps.foldl (fun old cs => cellsWord cs old 0) [1]

theorem fastRow_eq (steps : List Shape) : fastRow steps=finalRow steps := by
  simp [fastRow,finalRow,cellsWord_eq]

def fastMarked (b : ℕ) (steps : List Shape) (base : ℕ → ℕ) (r : ℕ) : ℕ :=
  let out:=fastRow steps
  capWord (unionWord (unionWord (field out (r-97) <<< base (r-97))
    (field out (r-81) <<< base (r-81))) (field out (r-145) <<< (base (r-145)+2))) b

theorem cap_mask (x b : ℕ) : capWord x b=x &&& ((1 <<< b)-1) := by
  rw [capWord, Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  split
  next small =>
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at small
    rcases small with h|h
    · exact False.elim (absurd h (Nat.two_pow_pos _).ne')
    · exact h
  next _ => rfl

theorem fastMarked_eq (b : ℕ) (ss : List Shape) (base : ℕ → ℕ) (r : ℕ) :
    fastMarked b ss base r=marked b ss base r := by
  simp only [fastMarked,marked,fastRow_eq,unionWord_eq,cap_mask]
end PrimeFourthWindows

namespace PrimeFourthWindows

theorem linkRules (K : ℕ) (base : ℕ → ℕ) (ds es : List ℕ) (xs ys : List Shape) (old : Shape)
    (a : compatible K base old.length ds xs=true)
    (b : validChain old xs=true)
    (rest : compatible K base (terminal old xs).length es ys=true ∧ validChain (terminal old xs) ys=true) :
    compatible K base old.length (ds++es) (xs++ys)=true ∧ validChain old (xs++ys)=true := by
  induction ds generalizing old xs with
  | nil =>
    cases xs with
    | nil => exact rest
    | cons _ _ => simp [compatible] at a
  | cons d ds ih =>
    cases xs with
    | nil => simp [compatible] at a
    | cons x xs =>
      obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨safe1,safe2⟩ := Bool.and_eq_true_iff.mp b
      obtain ⟨cc,ss⟩ := ih xs x cs safe2 rest
      exact ⟨Bool.and_eq_true_iff.mpr ⟨first,cc⟩,Bool.and_eq_true_iff.mpr ⟨safe1,ss⟩⟩

end PrimeFourthWindows

namespace FullCountInput
open PrimeFourthBand PrimeFourthWindows
def inputs : List ℕ := [10, 61, 119, 348, 543, 1166, 2947, 3848, 7809, 11774, 14245, 20332, 32877, 50489, 57691, 83963, 105882, 118326, 162292, 197743, 261426, 368872, 433585, 468962, 546165, 588159, 679364, 1083936, 1227083, 1467814, 1555421, 2053685, 2166190, 2531555, 2941299, 3240818, 3732271, 4277607, 4472013, 5545264, 5781200, 6275577, 6534330, 8258831, 10304056, 11063491, 11458577, 12280398, 13595036, 14055844, 16538025, 18176960, 19934794, 21817143, 22473252, 24530581, 25978498, 26726033, 30708545, 37011975, 38978966, 39991354, 42075163, 50015053, 53741324, 60409697, 61814515, 64697512, 69209634, 75588028, 80653661, 85969737, 89656928, 95408521, 103502487, 107737340, 116595554, 128423603, 130893217, 143779788, 146467188, 154755766, 160473625, 169345680, 181741270, 188188231, 191475284, 198178383, 219346552, 234371394, 242166869, 258339575, 266723142, 279679019, 307000902, 311742141, 356925699, 373025107, 401060175, 418622279, 436754938, 442928057, 461840496, 494699149, 515237580, 536408990, 543609010, 565644440, 588343089, 603850478, 611718133, 660550758, 703429984, 712250315, 730139562, 757602647, 785833279, 795416501, 854769496, 875272801, 906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766, 1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
theorem same : weights=inputs.reverse := by
  apply (congrArg (fun ps : List ℕ => ps.reverse.map (fun p => p^4/240)) primes_explicit).trans
  decide +kernel
end FullCountInput

namespace PrimeFourthUniversal
open Finset PrimeFourthRows PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthChunks
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

theorem option_whole {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (whole weights k).testBit (q-h)=true := by
  rw [option_rows small lim]
  constructor <;> rintro ⟨k,h,mem,cut,bit⟩ <;> refine ⟨k,h,mem,cut,?_⟩
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)] at bit
  · rwa [row_reverse _ _ _ (by omega),rows_whole _ _ _ _ (by omega)]

theorem from_reach {r q k h : ℕ} (small : r<240) (lim : 240*q+r≤340250525752)
    (opt : (k,h)∈options r) (hi : h≤q) (reach : Reach k (q-h)) :
    OMA.S_oeis_a121571.Rep (240*q+r) := by
  exact (option_rows small lim).mpr ⟨k,h,opt,hi,(row_spec _ _ (sort_nodup _ _) _ _ (by omega)).mpr reach⟩
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks
open scoped Classical

def solo (r k h b K : ℕ) (base : ℕ → ℕ) := (options r).all fun (j,s) =>
  decide (j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s))

def answerWord (ss : List Shape) (k w : ℕ) := capWord (field (fastRow ss) k) w

theorem exclusive {r k h b K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (match_ : compatible K base 1 ds ss=true) (guard : ℕ) (safe : validChain [(guard,0)] ss=true)
    (optionsOK : solo r k h b K base=true) (target : (k,h)∈options r)
    (inRange : k<(terminal [(guard,0)] ss).length)
    (cap : b≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small : r<240) (lim : 240*b+r≤340250525752) (q : ℕ) (within : q<b) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b-(base k+h))).testBit (q-(base k+h))=true := by
  have rule (j s : ℕ) (opt : (j,s)∈options r) :
      j≤K ∧ ((j,s)=(k,h) ∨ b≤base j+s) :=
    of_decide_eq_true (List.all_eq_true.mp optionsOK (j,s) opt)
  have raw (j s : ℕ) (hk : j≤K) (hs : s≤q) (hit : (whole weights j).testBit (q-s)=true) :
      base j+s≤q := by
    rw [same,all_raw K base at0 ds ss match_ _ hk,Nat.testBit_shiftLeft] at hit
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp hit
    have := of_decide_eq_true lo
    omega
  have transfer (enough : base k+h≤q) : (whole weights k).testBit (q-h)=
      (answerWord ss k (b-(base k+h))).testBit (q-(base k+h)) := by
    rw [answerWord,fastRow_eq,capWord_eq,trim_bit,decide_eq_true (by omega),Bool.true_and,same]
    rw [show q-h=base k+(q-(base k+h)) by omega]
    exact final_bit K base at0 ds ss match_ guard safe (rule k h target).1 inRange (by omega)
  rw [option_whole small (by omega)]
  constructor
  · rintro ⟨j,s,opt,hs,bit⟩
    have covered := raw j s (rule j s opt).1 hs bit
    rcases (rule j s opt).2 with eq|impossible
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨covered,(transfer covered).symm.trans bit⟩
    · omega
  · rintro ⟨enough,bit⟩
    exact ⟨k,h,target,by omega,(transfer enough).trans bit⟩

theorem count_word {P : ℕ → Prop} (b l word : ℕ) (size : word<2^(b-l)) (bound : b-l<4294967295)
    (same : ∀ q < b, P q ↔ l≤q ∧ word.testBit (q-l)=true) :
    ((range b).filter (fun q => ¬P q)).card=b-ones (b-l) word := by
  have count : ((range b).filter P).card=word.bitIndices.toFinset.card := by
    apply card_bij (fun q _ => q-l)
    · intro q h
      obtain ⟨qb,p⟩ := mem_filter.mp h
      exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ((same q (mem_range.mp qb)).mp p).2)
    · intro i hi j hj eq
      have a := ((same i (mem_range.mp (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2).1
      have c := ((same j (mem_range.mp (mem_filter.mp hj).1)).mp (mem_filter.mp hj).2).1
      omega
    · intro i hi
      have bit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small : i<b-l := by
        by_contra! no
        have upper : word<2^i := size.trans_le (Nat.pow_le_pow_right (by decide) no)
        simp [Nat.testBit_lt_two_pow upper] at bit
      refine ⟨l+i,mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,?_⟩⟩,by omega⟩
      simpa using bit
  rw [List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=word)),←ones_eq _ _ size bound] at count
  have sum := (range b).card_filter_add_card_filter_not P
  rw [count,card_range] at sum
  omega
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthBand PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
open scoped Classical

theorem bounded_count {r b k h K : ℕ} (base : ℕ → ℕ) (at0 : base 0=0) (ss : List Shape)
    (guard : ℕ) (aligned : compatible K base 1 inputs ss=true) (safe : validChain [(guard,0)] ss=true)
    (sel : solo r k h (b+h) K base=true) (opt : (k,h)∈options r)
    (covered : k<(terminal [(guard,0)] ss).length ∧
      b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r = b+h-ones (b-base k) (answerWord ss k (b-base k)) := by
  have limited : ∀ q < b+h, OMA.S_oeis_a121571.Rep (240*q+r) ↔
      base k+h≤q ∧ (answerWord ss k (b+h-(base k+h))).testBit (q-(base k+h))=true := by
    intro q qb
    exact exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim q qb
  have wordFits : answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)) := by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (b+h) (base k+h) _ wordFits (by omega) limited
  have subset : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
        ¬OMA.S_oeis_a121571.Rep (240*q+r)))=
      ((range (b+h)).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,max,_,no⟩
      refine ⟨?_,no⟩
      by_contra! out
      exact no (from_reach small max opt (by omega) (above (q-h) (by omega) (by omega)))
    · rintro ⟨low,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  rw [missed,subset,tally]
  rw [show b+h-(base k+h)=b-base k by omega]

end PrimeFourthUniversal

namespace R152
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007]
def base (k : ℕ) := bases[k]?.getD 0
end R152

namespace PrimeFourthWindows.SplitCount
open Finset PrimeFourthWide

def bits (x : ℕ) := x.bitIndices.toFinset
theorem mem_bits {x i : ℕ} : i∈bits x ↔ x.testBit i=true := by simp [bits,Nat.mem_bitIndices]
theorem card_bits (x : ℕ) : (bits x).card=x.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

theorem pop_separate (x y : ℕ) (dis : ∀ i,x.testBit i=true → y.testBit i=false) :
    (x ||| y).bitIndices.length=x.bitIndices.length+y.bitIndices.length := by
  have e : bits (x ||| y)=bits x ∪ bits y := by
    ext i
    simp [mem_bits,Nat.testBit_or]
  have no : Disjoint (bits x) (bits y) := by
    rw [Finset.disjoint_left]
    intro i a b
    have e := dis i (mem_bits.mp a)
    exact Bool.noConfusion (e.symm.trans (mem_bits.mp b))
  rw [←card_bits,←card_bits,←card_bits,e,Finset.card_union_of_disjoint no]

theorem pop_shift (x s : ℕ) : (x <<< s).bitIndices.length=x.bitIndices.length := by
  rw [←card_bits,←card_bits]
  symm
  apply card_bij (fun i _ => s+i)
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
    exact mem_bits.mp hi
  · intros;omega
  · intro i hi
    rw [mem_bits,Nat.testBit_shiftLeft,Bool.and_eq_true] at hi
    refine ⟨i-s,mem_bits.mpr hi.2,?_⟩
    have := of_decide_eq_true hi.1
    omega

def mask (w : ℕ) := (1 <<< w)-1
theorem mask_bit (w i : ℕ) : (mask w).testBit i=decide (i<w) := by
  simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

def holesAbove (b s low : ℕ) := (mask (b-s) ^^^ (low >>> s)) &&& mask (b-s)

theorem split_bits (b s low high extra h : ℕ) (late : b≤h) :
    let A:=low &&& mask b
    let D:=holesAbove b s A &&& high
    ((((high <<< s) ||| (extra <<< h) ||| low) &&& mask b).bitIndices.length)=
      A.bitIndices.length+D.bitIndices.length := by
  let A:=low &&& mask b
  let D:=holesAbove b s A &&& high
  change _=A.bitIndices.length+D.bitIndices.length
  have needed (i : ℕ) (seen : s≤ i) : D.testBit (i-s)=
      (decide (i<b) && (!(A.testBit i) && high.testBit (i-s))) := by
    dsimp only [D,holesAbove]
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,mask_bit,Nat.testBit_shiftRight,Nat.add_sub_of_le seen]
    have less : (i-s<b-s) ↔ i<b := by omega
    by_cases inside : i<b <;> cases A.testBit i <;> cases high.testBit (i-s) <;> simp [inside,less]
  have eq : (((high <<< s) ||| (extra <<< h) ||| low) &&& mask b)=A ||| (D <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,mask_bit]
    by_cases cut : i<b <;> by_cases seen : s≤ i
    · rw [needed i seen]
      have early : ¬h≤ i := by omega
      simp only [A,Nat.testBit_and,mask_bit,decide_eq_true cut,decide_eq_true seen,
        decide_eq_false early,Bool.false_and,Bool.or_false,Bool.and_true,Bool.true_and]
      cases low.testBit i <;> cases high.testBit (i-s) <;> decide
    · have early : ¬h≤ i := by omega
      simp [A,Nat.testBit_and,mask_bit,cut,seen,early]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen,needed i seen]
    · simp [A,Nat.testBit_and,mask_bit,cut,seen]
  have dis (i : ℕ) (lo : A.testBit i=true) : (D <<< s).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases seen : s≤ i
    · simp [seen,needed i seen,lo]
    · simp [seen]
  rw [eq,pop_separate _ _ dis,pop_shift]

end PrimeFourthWindows.SplitCount

namespace Rare7
open PrimeFourthWindows FullCountInput R152

private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([395068603,395072441])
def s2 := mk 61 ([395060855,395068654,395072441])
def s3 := mk 119 ([395049200,395060964,395068712,395072441])
def s4 := mk 348 ([395035303,395049538,395061251,395068941,395072441])
def s5 := mk 543 ([395015514,395035836,395050020,395061675,395069136,395072441])
def s6 := mk 1166 ([394983803,395016670,395036941,395051067,395062493,395069759,395072441])
def s7 := mk 2947 ([394936261,394986740,395019556,395039769,395053666,395064897,395071540,395072441])
def s8 := mk 3848 ([394882418,394940099,394990527,395023285,395043269,395056971,395067579,395072441])
def s9 := mk 7809 ([394806264,394890217,394947847,394998217,395030746,395050535,395063614,395072441])
def s10 := mk 11774 ([394712156,394818028,394901930,394959502,395009643,395041977,395061143,395072441])
def s11 := mk 14245 ([394608075,394726391,394832212,394916056,394973399,395023345,395055056,395072441])
def s12 := mk 20332 ([394466115,394628397,394746662,394852425,394936040,394993188,395042511,395072441])
def s13 := mk 32877 ([394301249,394498982,394661213,394779420,394884954,394968374,395024899,395072441])
def s14 := mk 50489 ([394090312,394351728,394549410,394711583,394829561,394934900,395017697,395072441])
def s15 := mk 57691 ([393779131,394147993,394409358,394606982,394768926,394886709,394991425,395072441])
def s16 := mk 83963 ([393429509,393863084,394231895,394493202,394690597,394852346,394969506,395072441])
def s17 := mk 105882 ([393066429,393535381,393968905,394337658,394598736,394795936,394957062,395072441])
def s18 := mk 118326 ([392638590,393184745,393653646,394087112,394455636,394716519,394913096,395072441])
def s19 := mk 162292 ([392212723,392800872,393346976,393815819,394249056,394617385,394877645,395072441])
def s20 := mk 197743 ([391731102,392410456,392998554,393544600,394013214,394446256,394813962,395072441])
def s21 := mk 261426 ([390908592,391992518,392671821,393259861,393805678,394274097,394706516,395072441])
def s22 := mk 368872 ([390050381,391277454,392361329,393040574,393628385,394174007,394641803,395072441])
def s23 := mk 433585 ([389016152,390483956,391710978,392794795,393473811,394061427,394606426,395072441])
def s24 := mk 468962 ([387929693,389485104,390952857,392179821,393263409,393942230,394529223,395072441])
def s25 := mk 546165 ([386422173,388475848,390031208,391498903,392725638,393809031,394487229,395072441])
def s26 := mk 588159 ([384844142,387010322,389063946,390619248,392086714,393313254,394396024,395072441])
def s27 := mk 679364 ([382991951,385523496,387689625,389743191,391298264,392765535,393991452,395072441])
def s28 := mk 1083936 ([381134588,384075877,386607371,388773442,390826779,392381657,393848305,395072441])
def s29 := mk 1227083 ([379120853,382361661,385302899,387834335,390000177,392053319,393607574,395072441])
def s30 := mk 1467814 ([376856396,380588657,383829414,386770594,389301801,391467448,393519967,395072441])
def s31 := mk 1555421 ([374134210,378411807,382144017,385384716,388325667,390856679,393021703,395072441])
def s32 := mk 2053685 ([371715882,376187885,380465431,384197583,387438053,390378809,392909198,395072441])
def s33 := mk 2166190 ([368336808,373882062,378354014,382631502,386363425,389603700,392543833,395072441])
def s34 := mk 2531555 ([365087163,370868353,376413556,380885450,385162709,388894437,392134089,395072441])
def s35 := mk 2941299 ([361752885,368028452,373809591,379354736,383826401,388103465,391834570,395072441])
def s36 := mk 3240818 ([358459373,364993693,371269209,377050290,382595206,387066676,391343117,395072441])
def s37 := mk 3732271 ([353932813,362191634,368725903,375001361,380782213,386326934,390797781,395072441])
def s38 := mk 4277607 ([347906364,358210410,366469180,373003391,379278620,385059277,390603375,395072441])
def s39 := mk 4472013 ([341314886,352378367,362682362,370941074,377475056,383750090,389530124,395072441])
def s40 := mk 5545264 ([335401573,346860140,357923570,368227507,376485990,383019777,389294188,395072441])
def s41 := mk 5781200 ([328902375,341182763,352641279,363704651,374008359,382266647,388799811,395072441])
def s42 := mk 6275577 ([321582916,335177942,347458279,358916737,369979880,380283393,388541058,395072441])
def s43 := mk 6534330 ([314061402,328117236,341712211,353992490,365450719,376513667,386816557,395072441])
def s44 := mk 8258831 ([305782208,322320223,336376006,349970923,362250973,373709007,384771332,395072441])
def s45 := mk 10304056 ([297909304,316086254,332624218,346679943,360274631,372554486,384011897,395072441])
def s46 := mk 11063491 ([289038001,308972785,327149684,343687590,357743086,371337579,383616811,395072441])
def s47 := mk 11458577 ([278679435,300496568,320431301,338608142,355145819,369201120,382794990,395072441])
def s48 := mk 12280398 ([268486581,290959823,312776905,332711580,350888192,367425674,381480352,395072441])
def s49 := mk 13595036 ([257551036,282081607,304554798,326371822,346306268,364482685,381019544,395072441])
def s50 := mk 14055844 ([245628382,271606870,296137390,318610523,340427318,360361569,378537363,395072441])
def s51 := mk 16538025 ([235440374,262166397,288144834,312675296,335148200,356964800,376898428,395072441])
def s52 := mk 18176960 ([222908789,253617324,280343296,306321675,330851908,353324617,375140594,395072441])
def s53 := mk 19934794 ([205831608,242843573,273552057,300277971,326256121,350786159,373258245,395072441])
def s54 := mk 21817143 ([188669785,227648741,264660655,295369081,322094766,348072721,372602136,395072441])
def s55 := mk 22473252 ([171151683,211143027,250121932,287133788,317841985,344567475,370544807,395072441])
def s56 := mk 24530581 ([153607101,195682254,235673547,274652394,311664021,342372023,369096890,395072441])
def s57 := mk 25978498 ([129570546,179585589,221660691,261651926,300630544,337641976,368349355,395072441])
def s58 := mk 26726033 ([102555255,156296569,206311561,248386605,288377611,327356034,364366843,395072441])
def s59 := mk 30708545 ([72854103,133263790,187005053,237019987,279094802,319085613,358063413,395072441])
def s60 := mk 37011975 ([48051563,109866068,170275704,224016909,274031614,316106234,356096422,395072441])
def s61 := mk 38978966 ([22333017,87030519,148844973,209254551,262995527,313010037,355084034,395072441])
def s62 := mk 39991354 ([0,62324361,127021812,188836208,249245557,302986338,353000225,395072441])
def s63 := mk 42075163 ([0,35189890,104399463,169096856,230911023,291320177,345060335,395072441])
def s64 := mk 50015053 ([0,9616915,85204882,154414397,219111561,280925533,341334064,395072441])
def s65 := mk 53741324 ([0,0,63358178,138946087,208155373,272852342,334665691,395072441])
def s66 := mk 60409697 ([0,0,43114214,123767756,199355436,268564527,333260873,395072441])
def s67 := mk 61814515 ([0,0,18958992,104928610,185581923,261169408,330377876,395072441])
def s68 := mk 64697512 ([0,0,0,83656385,169625774,250278892,325865754,395072441])
def s69 := mk 69209634 ([0,0,0,63209091,152865671,238834865,319487360,395072441])
def s70 := mk 75588028 ([0,0,0,43388598,138796771,228453156,314421727,395072441])
def s71 := mk 80653661 ([0,0,0,20539772,124041911,219449889,309105651,395072441])
def s72 := mk 85969737 (List.replicate 4 0 ++ [106509161,210011105,305418460,395072441])
def s73 := mk 89656928 (List.replicate 4 0 ++ [88428749,196165546,299666867,395072441])
def s74 := mk 95408521 (List.replicate 4 0 ++ [67241716,183836727,291572901,395072441])
def s75 := mk 103502487 (List.replicate 4 0 ++ [42320600,170743660,287338048,395072441])
def s76 := mk 107737340 (List.replicate 4 0 ++ [19164723,150057397,278479834,395072441])
def s77 := mk 116595554 (List.replicate 5 0 ++ [135759734,266651785,395072441])
def s78 := mk 128423603 (List.replicate 5 0 ++ [120403549,264182171,395072441])
def s79 := mk 130893217 (List.replicate 5 0 ++ [104829578,251295600,395072441])
def s80 := mk 143779788 (List.replicate 5 0 ++ [93853600,248608200,395072441])
def s81 := mk 146467188 (List.replicate 5 0 ++ [79847163,240319622,395072441])
def s82 := mk 154755766 (List.replicate 5 0 ++ [65257249,234601763,395072441])
def s83 := mk 160473625 (List.replicate 5 0 ++ [43989604,225729708,395072441])
def s84 := mk 169345680 (List.replicate 5 0 ++ [25147053,213334118,395072441])
def s85 := mk 181741270 (List.replicate 5 0 ++ [15413039,206887157,395072441])
def s86 := mk 188188231 (List.replicate 5 0 ++ [5422887,203600104,395072441])
def s87 := mk 191475284 (List.replicate 6 0 ++ [196897005,395072441])
def s88 := mk 198178383 (List.replicate 6 0 ++ [175728836,395072441])
def s89 := mk 219346552 (List.replicate 6 0 ++ [160703994,395072441])
def s90 := mk 234371394 (List.replicate 6 0 ++ [152908519,395072441])
def s91 := mk 242166869 (List.replicate 6 0 ++ [136735813,395072441])
def s92 := mk 258339575 (List.replicate 6 0 ++ [128352246,395072441])
def s93 := mk 266723142 (List.replicate 6 0 ++ [115396369,395072441])
def s94 := mk 279679019 (List.replicate 6 0 ++ [88074486,395072441])
def s95 := mk 307000902 (List.replicate 6 0 ++ [83333247,395072441])
def s96 := mk 311742141 (List.replicate 6 0 ++ [38149689,395072441])
def s97 := mk 356925699 (List.replicate 6 0 ++ [22050281,395072441])
def s98 := mk 373025107 (List.replicate 7 0 ++ [395072441])
def s99 := mk 401060175 (List.replicate 7 0 ++ [395072441])
def s100 := mk 418622279 (List.replicate 7 0 ++ [395072441])
def s101 := mk 436754938 (List.replicate 7 0 ++ [395072441])
def s102 := mk 442928057 (List.replicate 7 0 ++ [395072441])
def s103 := mk 461840496 (List.replicate 7 0 ++ [395072441])
def s104 := mk 494699149 (List.replicate 7 0 ++ [395072441])
def s105 := mk 515237580 (List.replicate 7 0 ++ [395072441])
def s106 := mk 536408990 (List.replicate 7 0 ++ [395072441])
def s107 := mk 543609010 (List.replicate 7 0 ++ [395072441])
def s108 := mk 565644440 (List.replicate 7 0 ++ [395072441])
def s109 := mk 588343089 (List.replicate 7 0 ++ [395072441])
def s110 := mk 603850478 (List.replicate 7 0 ++ [395072441])
def s111 := mk 611718133 (List.replicate 7 0 ++ [395072441])
def s112 := mk 660550758 (List.replicate 7 0 ++ [395072441])
def s113 := mk 703429984 (List.replicate 7 0 ++ [395072441])
def s114 := mk 712250315 (List.replicate 7 0 ++ [395072441])
def s115 := mk 730139562 (List.replicate 7 0 ++ [395072441])
def s116 := mk 757602647 (List.replicate 7 0 ++ [395072441])
def s117 := mk 785833279 (List.replicate 7 0 ++ [395072441])
def s118 := mk 795416501 (List.replicate 7 0 ++ [395072441])
def s119 := mk 854769496 (List.replicate 7 0 ++ [395072441])
def s120 := mk 875272801 (List.replicate 7 0 ++ [395072441])
def s121 := mk 906716613 (List.replicate 7 0 ++ [395072441])
def s122 := mk 949950439 (List.replicate 7 0 ++ [395072441])
def s123 := mk 1006145595 (List.replicate 7 0 ++ [395072441])
def s124 := mk 1052867449 (List.replicate 7 0 ++ [395072441])
def s125 := mk 1113536148 (List.replicate 7 0 ++ [395072441])
def s126 := mk 1163928766 (List.replicate 7 0 ++ [395072441])
def s127 := mk 1202831123 (List.replicate 7 0 ++ [395072441])
def s128 := mk 1242700611 (List.replicate 7 0 ++ [395072441])
def s129 := mk 1269825410 (List.replicate 7 0 ++ [395072441])
def s130 := mk 1325404700 (List.replicate 7 0 ++ [395072441])
def s131 := mk 1368271485 (List.replicate 7 0 ++ [395072441])
def s132 := mk 1397421386 (List.replicate 7 0 ++ [395072441])
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 7 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(395072441,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 7 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 7 base 8 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 7 base 8 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 7 base 8 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 7 base 8 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 7 base 8 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 7 base 8 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 7 base 8 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 7 base 8 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 7 base 8 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 7 base 8 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 7 base 8 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 7 base 8 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 7 base 8 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 7 base 8 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 7 base 8 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 7 base 8 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 7 base 8 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 7 base 8 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 7 base 8 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 7 base 8 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 7 base 8 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 7 base 8 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 7 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 7 base 8 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 7 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 7 base 8 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 7 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 7 base 8 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 7 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 7 base 8 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 7 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 7 base 8 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 7 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 7 base 8 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 7 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 7 base 8 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 7 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 7 base 8 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 7 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 7 base 8 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 7 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 7 base 8 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 7 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 7 base 8 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 7 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 7 base 8 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 7 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 7 base 8 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 7 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 7 base 8 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 7 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 7 base 8 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 7 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 7 base 8 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 7 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 7 base 8 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 7 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 7 base 8 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 7 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 7 base 8 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 7 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 7 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 7 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 7 base 1 dd1 xx1=true ∧ validChain [(395072441,0)] xx1=true :=
  linkRules 7 base ds1 dd2 xs1 xx2 [(395072441,0)] c1 v1 both2
theorem aligned : compatible 7 base 1 inputs steps=true := both1.1
theorem safe : validChain [(395072441,0)] steps=true := both1.2
end Rare7

namespace PrimeFourthWindows.Gaps
inductive Tree where
  | leaf
  | branch (dist : ℕ) (left right : Tree)
  deriving Repr

def width : Tree → ℕ
  | .leaf => 1
  | .branch d l r => max (width l) (d+width r)

def valid : Tree → Bool
  | .leaf => true
  | .branch d l r => decide (width l≤d) && valid l && valid r

def word : Tree → ℕ
  | .leaf => 1
  | .branch d l r => word l ||| (word r <<< d)

def has : Tree → ℕ → Bool
  | .leaf,i => i==0
  | .branch d l r,i => if i < d then has l i else has r (i-d)

def visit (p : ℕ → Bool) : Tree → ℕ → Bool
  | .leaf,i => p i
  | .branch d l r,i => visit p l i && visit p r (i+d)

theorem clear_above (s : Tree) {i : ℕ} (hi : width s≤ i) : (word s).testBit i=false := by
  induction s generalizing i with
  | leaf => cases i <;> simp_all [width,word,Nat.testBit_succ]
  | branch d l r hl hr =>
    have b := max_le_iff.mp hi
    rw [word,Nat.testBit_or,Nat.testBit_shiftLeft,hl b.1,hr (by omega)]
    simp

theorem has_eq (s : Tree) (ok : valid s=true) (i : ℕ) : has s i=(word s).testBit i := by
  induction s generalizing i with
  | leaf => cases i <;> simp [word,has,Nat.testBit_succ]
  | branch d l r hl hr =>
    obtain ⟨⟨len,lv⟩,rv⟩ := by simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using ok
    rw [word,Nat.testBit_or,Nat.testBit_shiftLeft,has]
    by_cases early : i < d
    · simp [early,show ¬ d ≤  i by omega,hl lv]
    · simp [early,show d≤ i by omega,clear_above l (by omega : width l≤ i),hr rv]

theorem visit_sound (s : Tree) (p : ℕ → Bool) {off i : ℕ}
    (all : visit p s off=true) (hit : has s i=true) : p (off+i)=true := by
  induction s generalizing off i with
  | leaf =>
    have z : i=0 := by simpa [has] using hit
    simpa [z,visit] using all
  | branch d l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
    by_cases early : i < d
    · exact hl a (by simpa [has,early] using hit)
    · have use := hr b (by simpa [has,early] using hit : has r (i-d)=true)
      simpa only [show (off+d)+(i-d)=off+i by omega] using use

def markedGap (s : Tree) (offset q : ℕ) := decide (offset≤q) && has s (q-offset)

theorem marked_eq (s : Tree) (ok : valid s=true) (off i : ℕ) :
    markedGap s off i=(word s <<< off).testBit i := by
  simp only [markedGap,Nat.testBit_shiftLeft,has_eq s ok]

theorem complementary {x lo size i : ℕ} {s : Tree} {off : ℕ} (ok : valid s=true)
    (checked : ((x >>> lo) ^^^ SplitCount.mask size) &&& SplitCount.mask size=word s <<< off)
    (low : lo≤ i) (hi : i < lo+size) (no : markedGap s off (i-lo)=false) : x.testBit i=true := by
  have b := congrArg (fun n : ℕ => n.testBit (i-lo)) checked
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,SplitCount.mask_bit,
    show lo+(i-lo)=i by omega,decide_eq_true (show i-lo<size by omega),Bool.and_true,
    ←marked_eq s ok] at b
  cases xx : x.testBit i <;> simp_all
end PrimeFourthWindows.Gaps

namespace PrimeFourthCover.Eight
open PrimeFourthWindows PrimeFourthWindows.Gaps PrimeFourthWindows.SplitCount PrimeFourthBand PrimeFourthRows PrimeFourthChunks FullCountInput
def g0 : Tree := (.branch 312351 (.branch 204057 (.branch 78536 (.branch 75887 (.branch 60674 .leaf .leaf) (.branch 1582 .leaf .leaf)) (.branch 45077 (.branch 36254 .leaf .leaf) (.branch 15045 .leaf .leaf))) (.branch 48950 (.branch 27955 (.branch 27319 .leaf .leaf) (.branch 19151 .leaf .leaf)) (.branch 24582 (.branch 486 .leaf .leaf) (.branch 1462 .leaf .leaf)))) (.branch 127751 (.branch 47229 (.branch 33384 (.branch 25207 .leaf .leaf) (.branch 2431 .leaf .leaf)) (.branch 37648 (.branch 33670 .leaf .leaf) (.branch 36686 .leaf .leaf))) (.branch 56420 (.branch 10530 (.branch 2380 .leaf .leaf) (.branch 42510 .leaf .leaf)) (.branch 17394 (.branch 11403 .leaf .leaf) (.branch 9799 .leaf .leaf)))))
def g1 : Tree := (.branch 596332 (.branch 286507 (.branch 127166 (.branch 43271 (.branch 3049 .leaf .leaf) (.branch 65416 .leaf .leaf)) (.branch 109507 (.branch 2363 .leaf .leaf) (.branch 46019 .leaf .leaf))) (.branch 161245 (.branch 90620 (.branch 4193 .leaf .leaf) (.branch 15766 .leaf .leaf)) (.branch 61569 (.branch 48063 .leaf .leaf) (.branch 8074 .leaf .leaf)))) (.branch 295528 (.branch 33551 (.branch 22644 (.branch 190 .leaf .leaf) (.branch 4641 .leaf .leaf)) (.branch 59072 (.branch 1731 .leaf .leaf) (.branch 150267 .leaf .leaf))) (.branch 92378 (.branch 38947 (.branch 36880 .leaf .leaf) (.branch 41588 .leaf .leaf)) (.branch 11543 (.branch 8085 .leaf .leaf) (.branch 5746 .leaf .leaf)))))
def g2 : Tree := (.branch 544680 (.branch 292282 (.branch 252593 (.branch 19841 (.branch 10377 .leaf .leaf) (.branch 126621 .leaf .leaf)) (.branch 13209 (.branch 1809 .leaf .leaf) (.branch 20825 .leaf .leaf))) (.branch 142755 (.branch 132901 (.branch 85839 .leaf .leaf) (.branch 327 .leaf .leaf)) (.branch 36710 (.branch 22073 .leaf .leaf) (.branch 54302 .leaf .leaf)))) (.branch 346603 (.branch 185080 (.branch 64087 (.branch 49671 .leaf .leaf) (.branch 59579 .leaf .leaf)) (.branch 16455 (.branch 14207 .leaf .leaf) (.branch 9647 .leaf .leaf))) (.branch 239785 (.branch 168532 (.branch 157556 .leaf .leaf) (.branch 9373 .leaf .leaf)) (.branch 43004 (.branch 29393 .leaf .leaf) (.branch 11934 .leaf .leaf)))))
def g3 : Tree := (.branch 521710 (.branch 188013 (.branch 69901 (.branch 10023 (.branch 7456 .leaf .leaf) (.branch 49147 .leaf .leaf)) (.branch 34483 (.branch 11267 .leaf .leaf) (.branch 14586 .leaf .leaf))) (.branch 199777 (.branch 132900 (.branch 64481 .leaf .leaf) (.branch 35264 .leaf .leaf)) (.branch 88577 (.branch 24266 .leaf .leaf) (.branch 3185 .leaf .leaf)))) (.branch 313595 (.branch 77896 (.branch 32031 (.branch 31915 .leaf .leaf) (.branch 39586 .leaf .leaf)) (.branch 149929 (.branch 62520 .leaf .leaf) (.branch 74114 .leaf .leaf))) (.branch 193210 (.branch 58049 (.branch 43122 .leaf .leaf) (.branch 33462 .leaf .leaf)) (.branch 47255 (.branch 35814 .leaf .leaf) (.branch 17153 .leaf .leaf)))))
def g4 : Tree := (.branch 478430 (.branch 139462 (.branch 46642 (.branch 32719 (.branch 27534 .leaf .leaf) (.branch 5538 .leaf .leaf)) (.branch 6657 (.branch 1768 .leaf .leaf) (.branch 81913 .leaf .leaf))) (.branch 182104 (.branch 18993 (.branch 13481 .leaf .leaf) (.branch 112893 .leaf .leaf)) (.branch 67977 (.branch 43979 .leaf .leaf) (.branch 76336 .leaf .leaf)))) (.branch 395415 (.branch 223454 (.branch 203207 (.branch 88304 .leaf .leaf) (.branch 20168 .leaf .leaf)) (.branch 75775 (.branch 27437 .leaf .leaf) (.branch 55301 .leaf .leaf))) (.branch 213214 (.branch 130118 (.branch 65763 .leaf .leaf) (.branch 75555 .leaf .leaf)) (.branch 124175 (.branch 55506 .leaf .leaf) (.branch 75609 .leaf .leaf)))))
def g5 : Tree := (.branch 610425 (.branch 265302 (.branch 166436 (.branch 61591 (.branch 19822 .leaf .leaf) (.branch 64521 .leaf .leaf)) (.branch 60996 (.branch 40365 .leaf .leaf) (.branch 9412 .leaf .leaf))) (.branch 233960 (.branch 179451 (.branch 10655 .leaf .leaf) (.branch 39026 .leaf .leaf)) (.branch 38131 (.branch 16796 .leaf .leaf) (.branch 45209 .leaf .leaf)))) (.branch 364208 (.branch 213435 (.branch 200101 (.branch 71201 .leaf .leaf) (.branch 8591 .leaf .leaf)) (.branch 38879 (.branch 4614 .leaf .leaf) (.branch 27149 .leaf .leaf))) (.branch 52707 (.branch 20332 (.branch 17299 .leaf .leaf) (.branch 19958 .leaf .leaf)) (.branch 36356 (.branch 21913 .leaf .leaf) (.branch 80716 .leaf .leaf)))))
def g6 : Tree := (.branch 567086 (.branch 312522 (.branch 93579 (.branch 48178 (.branch 2431 .leaf .leaf) (.branch 31478 .leaf .leaf)) (.branch 16462 (.branch 1308 .leaf .leaf) (.branch 8109 .leaf .leaf))) (.branch 196883 (.branch 30198 (.branch 4018 .leaf .leaf) (.branch 152880 .leaf .leaf)) (.branch 44370 (.branch 43169 .leaf .leaf) (.branch 7470 .leaf .leaf)))) (.branch 107162 (.branch 49504 (.branch 8228 (.branch 1496 .leaf .leaf) (.branch 30804 .leaf .leaf)) (.branch 36584 (.branch 4199 .leaf .leaf) (.branch 3859 .leaf .leaf))) (.branch 80195 (.branch 29348 (.branch 8394 .leaf .leaf) (.branch 20257 .leaf .leaf)) (.branch 178905 (.branch 158678 .leaf .leaf) (.branch 94965 .leaf .leaf)))))
def g7 : Tree := (.branch 355875 (.branch 198367 (.branch 139179 (.branch 61932 (.branch 54876 .leaf .leaf) (.branch 71552 .leaf .leaf)) (.branch 25609 (.branch 4511 .leaf .leaf) (.branch 23868 .leaf .leaf))) (.branch 104312 (.branch 79420 (.branch 54831 .leaf .leaf) (.branch 8759 .leaf .leaf)) (.branch 22990 (.branch 14303 .leaf .leaf) (.branch 8198 .leaf .leaf)))) (.branch 424775 (.branch 259025 (.branch 88726 (.branch 18561 .leaf .leaf) (.branch 86666 .leaf .leaf)) (.branch 41600 (.branch 35741 .leaf .leaf) (.branch 8931 .leaf .leaf))) (.branch 249125 (.branch 136331 (.branch 43888 .leaf .leaf) (.branch 78192 .leaf .leaf)) (.branch 72641 (.branch 31178 .leaf .leaf) (.branch 151963 .leaf .leaf)))))
def g8 : Tree := (.branch 537251 (.branch 170340 (.branch 83174 (.branch 48529 (.branch 33021 .leaf .leaf) (.branch 6007 .leaf .leaf)) (.branch 23842 (.branch 9197 .leaf .leaf) (.branch 7384 .leaf .leaf))) (.branch 229514 (.branch 80716 (.branch 54339 .leaf .leaf) (.branch 111411 .leaf .leaf)) (.branch 123604 (.branch 91299 .leaf .leaf) (.branch 13487 .leaf .leaf)))) (.branch 297024 (.branch 141151 (.branch 42653 (.branch 5916 .leaf .leaf) (.branch 74973 .leaf .leaf)) (.branch 45139 (.branch 4709 .leaf .leaf) (.branch 59462 .leaf .leaf))) (.branch 190893 (.branch 41457 (.branch 15107 .leaf .leaf) (.branch 118768 .leaf .leaf)) (.branch 37621 (.branch 1598 .leaf .leaf) (.branch 47828 .leaf .leaf)))))
def g9 : Tree := (.branch 862087 (.branch 370369 (.branch 270776 (.branch 123057 (.branch 3145 .leaf .leaf) (.branch 44291 .leaf .leaf)) (.branch 94720 (.branch 94588 .leaf .leaf) (.branch 650 .leaf .leaf))) (.branch 197431 (.branch 154636 (.branch 65868 .leaf .leaf) (.branch 11764 .leaf .leaf)) (.branch 205751 (.branch 20111 .leaf .leaf) (.branch 45968 .leaf .leaf)))) (.branch 597302 (.branch 405467 (.branch 220864 (.branch 199298 .leaf .leaf) (.branch 72709 .leaf .leaf)) (.branch 76268 (.branch 46070 .leaf .leaf) (.branch 102079 .leaf .leaf))) (.branch 349547 (.branch 160048 (.branch 121554 .leaf .leaf) (.branch 187588 .leaf .leaf)) (.branch 115128 (.branch 45679 .leaf .leaf) (.branch 7799 .leaf .leaf)))))
def g10 : Tree := (.branch 1366273 (.branch 885598 (.branch 243637 (.branch 143714 (.branch 118513 .leaf .leaf) (.branch 52091 .leaf .leaf)) (.branch 100891 (.branch 79958 .leaf .leaf) (.branch 21097 .leaf .leaf))) (.branch 289367 (.branch 95920 (.branch 20956 .leaf .leaf) (.branch 111235 .leaf .leaf)) (.branch 126061 (.branch 86917 .leaf .leaf) (.branch 63700 .leaf .leaf)))) (.branch 515684 (.branch 303031 (.branch 180713 (.branch 168204 .leaf .leaf) (.branch 71607 .leaf .leaf)) (.branch 91256 (.branch 48229 .leaf .leaf) (.branch 107389 .leaf .leaf))) (.branch 279497 (.branch 52445 (.branch 15742 .leaf .leaf) (.branch 49011 .leaf .leaf)) (.branch 57307 (.branch 19958 .leaf .leaf) (.branch 99144 .leaf .leaf)))))
def g11 : Tree := (.branch 1014196 (.branch 470197 (.branch 110799 (.branch 82875 (.branch 26429 .leaf .leaf) (.branch 16875 .leaf .leaf)) (.branch 248224 (.branch 132873 .leaf .leaf) (.branch 9186 .leaf .leaf))) (.branch 237575 (.branch 83629 (.branch 72215 .leaf .leaf) (.branch 11203 .leaf .leaf)) (.branch 147771 (.branch 40262 .leaf .leaf) (.branch 71851 .leaf .leaf)))) (.branch 699370 (.branch 603303 (.branch 229399 (.branch 82315 .leaf .leaf) (.branch 143089 .leaf .leaf)) (.branch 7956 (.branch 2057 .leaf .leaf) (.branch 34765 .leaf .leaf))) (.branch 222524 (.branch 157199 (.branch 138680 .leaf .leaf) (.branch 11635 .leaf .leaf)) (.branch 75843 (.branch 46852 .leaf .leaf) (.branch 28832 .leaf .leaf)))))
def g12 : Tree := (.branch 1103504 (.branch 522981 (.branch 282285 (.branch 204350 (.branch 139129 .leaf .leaf) (.branch 55342 .leaf .leaf)) (.branch 25272 (.branch 5889 .leaf .leaf) (.branch 141753 .leaf .leaf))) (.branch 172506 (.branch 30539 (.branch 18520 .leaf .leaf) (.branch 95924 .leaf .leaf)) (.branch 279997 (.branch 183277 .leaf .leaf) (.branch 41626 .leaf .leaf)))) (.branch 480107 (.branch 182981 (.branch 125766 (.branch 28305 .leaf .leaf) (.branch 20866 .leaf .leaf)) (.branch 199247 (.branch 134783 .leaf .leaf) (.branch 70670 .leaf .leaf))) (.branch 199173 (.branch 72308 (.branch 36738 .leaf .leaf) (.branch 109031 .leaf .leaf)) (.branch 26417 (.branch 1417 .leaf .leaf) (.branch 5577 .leaf .leaf)))))
def g13 : Tree := (.branch 684573 (.branch 319022 (.branch 118432 (.branch 58072 (.branch 34629 .leaf .leaf) (.branch 40494 .leaf .leaf)) (.branch 6484 (.branch 2132 .leaf .leaf) (.branch 843 .leaf .leaf))) (.branch 145327 (.branch 11802 (.branch 11 .leaf .leaf) (.branch 98137 .leaf .leaf)) (.branch 186938 (.branch 158705 .leaf .leaf) (.branch 26221 .leaf .leaf)))) (.branch 450731 (.branch 191471 (.branch 107543 (.branch 71026 .leaf .leaf) (.branch 59527 .leaf .leaf)) (.branch 181197 (.branch 129493 .leaf .leaf) (.branch 49085 .leaf .leaf))) (.branch 165683 (.branch 20526 (.branch 15001 .leaf .leaf) (.branch 77418 .leaf .leaf)) (.branch 266787 (.branch 193001 .leaf .leaf) (.branch 124774 .leaf .leaf)))))
def g14 : Tree := (.branch 1284155 (.branch 639726 (.branch 158275 (.branch 76115 (.branch 16421 .leaf .leaf) (.branch 47144 .leaf .leaf)) (.branch 308945 (.branch 181701 .leaf .leaf) (.branch 9538 .leaf .leaf))) (.branch 434282 (.branch 143446 (.branch 128418 .leaf .leaf) (.branch 126854 .leaf .leaf)) (.branch 78274 (.branch 22984 .leaf .leaf) (.branch 106625 .leaf .leaf)))) (.branch 344434 (.branch 169803 (.branch 106533 (.branch 49154 .leaf .leaf) (.branch 52781 .leaf .leaf)) (.branch 63529 (.branch 25572 .leaf .leaf) (.branch 40732 .leaf .leaf))) (.branch 183559 (.branch 143949 (.branch 71903 .leaf .leaf) (.branch 13498 .leaf .leaf)) (.branch 40365 (.branch 32045 .leaf .leaf) (.branch 30784 .leaf .leaf)))))
def g15 : Tree := (.branch 675438 (.branch 375099 (.branch 240731 (.branch 191658 (.branch 31892 .leaf .leaf) (.branch 22111 .leaf .leaf)) (.branch 69706 (.branch 30940 .leaf .leaf) (.branch 13209 .leaf .leaf))) (.branch 71695 (.branch 51051 (.branch 21307 .leaf .leaf) (.branch 12909 .leaf .leaf)) (.branch 156275 (.branch 6307 .leaf .leaf) (.branch 31507 .leaf .leaf)))) (.branch 774424 (.branch 514348 (.branch 277933 (.branch 214982 .leaf .leaf) (.branch 214468 .leaf .leaf)) (.branch 106662 (.branch 79791 .leaf .leaf) (.branch 20321 .leaf .leaf))) (.branch 136759 (.branch 49746 (.branch 28186 .leaf .leaf) (.branch 16101 .leaf .leaf)) (.branch 304514 (.branch 177010 .leaf .leaf) (.branch 109510 .leaf .leaf)))))
def g16 : Tree := (.branch 969645 (.branch 538746 (.branch 208793 (.branch 40663 (.branch 16343 .leaf .leaf) (.branch 164543 .leaf .leaf)) (.branch 149968 (.branch 53323 .leaf .leaf) (.branch 152037 .leaf .leaf))) (.branch 274210 (.branch 188319 (.branch 25194 .leaf .leaf) (.branch 3210 .leaf .leaf)) (.branch 138527 (.branch 127217 .leaf .leaf) (.branch 10179 .leaf .leaf)))) (.branch 838518 (.branch 255810 (.branch 33864 (.branch 11322 .leaf .leaf) (.branch 125164 .leaf .leaf)) (.branch 224695 (.branch 30946 .leaf .leaf) (.branch 10727 .leaf .leaf))) (.branch 180694 (.branch 118905 (.branch 99848 .leaf .leaf) (.branch 35360 .leaf .leaf)) (.branch 504855 (.branch 145197 .leaf .leaf) (.branch 68510 .leaf .leaf)))))
def g17 : Tree := (.branch 1151020 (.branch 719355 (.branch 423919 (.branch 117715 (.branch 13380 .leaf .leaf) (.branch 199036 .leaf .leaf)) (.branch 50721 (.branch 16144 .leaf .leaf) (.branch 71656 .leaf .leaf))) (.branch 254735 (.branch 183053 (.branch 57239 .leaf .leaf) (.branch 10907 .leaf .leaf)) (.branch 76102 (.branch 64559 .leaf .leaf) (.branch 93432 .leaf .leaf)))) (.branch 930631 (.branch 587458 (.branch 299676 (.branch 138658 .leaf .leaf) (.branch 86502 .leaf .leaf)) (.branch 190784 (.branch 41769 .leaf .leaf) (.branch 132499 .leaf .leaf))) (.branch 329147 (.branch 201643 (.branch 29212 .leaf .leaf) (.branch 86190 .leaf .leaf)) (.branch 89195 (.branch 7085 .leaf .leaf) (.branch 86422 .leaf .leaf)))))
def g18 : Tree := (.branch 1207531 (.branch 302690 (.branch 251554 (.branch 193516 (.branch 90751 .leaf .leaf) (.branch 21862 .leaf .leaf)) (.branch 33276 (.branch 9809 .leaf .leaf) (.branch 17782 .leaf .leaf))) (.branch 596207 (.branch 246126 (.branch 196469 .leaf .leaf) (.branch 248897 .leaf .leaf)) (.branch 224237 (.branch 99620 .leaf .leaf) (.branch 26727 .leaf .leaf)))) (.branch 324871 (.branch 252536 (.branch 157727 (.branch 89737 .leaf .leaf) (.branch 69989 .leaf .leaf)) (.branch 45230 (.branch 26656 .leaf .leaf) (.branch 14662 .leaf .leaf))) (.branch 449888 (.branch 99239 (.branch 66232 .leaf .leaf) (.branch 27235 .leaf .leaf)) (.branch 214149 (.branch 94707 .leaf .leaf) (.branch 30770 .leaf .leaf)))))
def g19 : Tree := (.branch 1065168 (.branch 489725 (.branch 219674 (.branch 119301 (.branch 35009 .leaf .leaf) (.branch 18460 .leaf .leaf)) (.branch 226174 (.branch 13572 .leaf .leaf) (.branch 1925 .leaf .leaf))) (.branch 291679 (.branch 164254 (.branch 64141 .leaf .leaf) (.branch 6817 .leaf .leaf)) (.branch 210236 (.branch 184406 .leaf .leaf) (.branch 56121 .leaf .leaf)))) (.branch 826904 (.branch 416643 (.branch 199342 (.branch 17602 .leaf .leaf) (.branch 176280 .leaf .leaf)) (.branch 272163 (.branch 51357 .leaf .leaf) (.branch 56243 .leaf .leaf))) (.branch 583117 (.branch 171887 (.branch 65314 .leaf .leaf) (.branch 179129 .leaf .leaf)) (.branch 184104 (.branch 168868 .leaf .leaf) (.branch 52638 .leaf .leaf)))))
def g20 : Tree := (.branch 1723970 (.branch 512459 (.branch 299649 (.branch 83810 (.branch 83005 .leaf .leaf) (.branch 69456 .leaf .leaf)) (.branch 95482 (.branch 86619 .leaf .leaf) (.branch 7259 .leaf .leaf))) (.branch 462984 (.branch 326950 (.branch 207508 .leaf .leaf) (.branch 66300 .leaf .leaf)) (.branch 40596 (.branch 23086 .leaf .leaf) (.branch 31603 .leaf .leaf)))) (.branch 838225 (.branch 453282 (.branch 104193 (.branch 89750 .leaf .leaf) (.branch 330474 .leaf .leaf)) (.branch 295596 (.branch 43186 .leaf .leaf) (.branch 9332 .leaf .leaf))) (.branch 313781 (.branch 108329 (.branch 17368 .leaf .leaf) (.branch 201422 .leaf .leaf)) (.branch 112645 (.branch 78998 .leaf .leaf) (.branch 58799 .leaf .leaf)))))
def g21 : Tree := (.branch 2835362 (.branch 1606840 (.branch 1307878 (.branch 252053 (.branch 43888 .leaf .leaf) (.branch 715655 .leaf .leaf)) (.branch 47685 (.branch 1768 .leaf .leaf) (.branch 105689 .leaf .leaf))) (.branch 574362 (.branch 40052 (.branch 38403 .leaf .leaf) (.branch 264248 .leaf .leaf)) (.branch 443173 (.branch 108280 .leaf .leaf) (.branch 108511 .leaf .leaf)))) (.branch 1872601 (.branch 1035232 (.branch 367081 (.branch 191794 .leaf .leaf) (.branch 427833 .leaf .leaf)) (.branch 392054 (.branch 133042 .leaf .leaf) (.branch 436849 .leaf .leaf))) (.branch 564876 (.branch 419809 (.branch 158223 .leaf .leaf) (.branch 21307 .leaf .leaf)) (.branch 559923 (.branch 128883 .leaf .leaf) (.branch 187838 .leaf .leaf)))))
def g22 : Tree := (.branch 1481815 (.branch 654197 (.branch 201341 (.branch 70431 (.branch 34136 .leaf .leaf) (.branch 55940 .leaf .leaf)) (.branch 117494 (.branch 44642 .leaf .leaf) (.branch 189566 .leaf .leaf))) (.branch 338664 (.branch 90896 (.branch 20877 .leaf .leaf) (.branch 63699 .leaf .leaf)) (.branch 454036 (.branch 301182 .leaf .leaf) (.branch 14521 .leaf .leaf)))) (.branch 892918 (.branch 265421 (.branch 159273 (.branch 80822 .leaf .leaf) (.branch 102459 .leaf .leaf)) (.branch 428818 (.branch 296140 .leaf .leaf) (.branch 131859 .leaf .leaf))) (.branch 292383 (.branch 39689 (.branch 20917 .leaf .leaf) (.branch 128193 .leaf .leaf)) (.branch 187473 (.branch 92001 .leaf .leaf) (.branch 13185 .leaf .leaf)))))
def g23 : Tree := (.branch 2576004 (.branch 1226040 (.branch 551317 (.branch 371620 (.branch 162487 .leaf .leaf) (.branch 157805 .leaf .leaf)) (.branch 209314 (.branch 43394 .leaf .leaf) (.branch 360554 .leaf .leaf))) (.branch 153442 (.branch 48987 (.branch 4189 .leaf .leaf) (.branch 68653 .leaf .leaf)) (.branch 734893 (.branch 515723 .leaf .leaf) (.branch 79791 .leaf .leaf)))) (.branch 1157492 (.branch 420093 (.branch 170142 (.branch 107820 .leaf .leaf) (.branch 119262 .leaf .leaf)) (.branch 510952 (.branch 509405 .leaf .leaf) (.branch 218257 .leaf .leaf))) (.branch 1731535 (.branch 668382 (.branch 253474 .leaf .leaf) (.branch 239785 .leaf .leaf)) (.branch 1037377 (.branch 141076 .leaf .leaf) (.branch 80961 .leaf .leaf)))))
def g24 : Tree := (.branch 3298793 (.branch 2022232 (.branch 1442484 (.branch 371648 (.branch 89515 .leaf .leaf) (.branch 750958 .leaf .leaf)) (.branch 375207 (.branch 49725 .leaf .leaf) (.branch 63624 .leaf .leaf))) (.branch 387790 (.branch 70928 (.branch 59163 .leaf .leaf) (.branch 24411 .leaf .leaf)) (.branch 404107 (.branch 129931 .leaf .leaf) (.branch 75113 .leaf .leaf)))) (.branch 1405560 (.branch 733590 (.branch 192218 (.branch 185861 .leaf .leaf) (.branch 35204 .leaf .leaf)) (.branch 319464 (.branch 232856 .leaf .leaf) (.branch 271841 .leaf .leaf))) (.branch 556297 (.branch 30953 (.branch 11713 .leaf .leaf) (.branch 435656 .leaf .leaf)) (.branch 379236 (.branch 161901 .leaf .leaf) (.branch 400894 .leaf .leaf)))))
def g25 : Tree := (.branch 3518660 (.branch 1981316 (.branch 1323841 (.branch 250886 (.branch 233648 .leaf .leaf) (.branch 456742 .leaf .leaf)) (.branch 135031 (.branch 65093 .leaf .leaf) (.branch 55692 .leaf .leaf))) (.branch 1350973 (.branch 624716 (.branch 110721 .leaf .leaf) (.branch 262354 .leaf .leaf)) (.branch 30797 (.branch 21216 .leaf .leaf) (.branch 148383 .leaf .leaf)))) (.branch 963271 (.branch 231982 (.branch 178721 (.branch 8551 .leaf .leaf) (.branch 21216 .leaf .leaf)) (.branch 647309 (.branch 364014 .leaf .leaf) (.branch 42834 .leaf .leaf))) (.branch 703573 (.branch 528775 (.branch 346086 .leaf .leaf) (.branch 15990 .leaf .leaf)) (.branch 278239 (.branch 6058 .leaf .leaf) (.branch 266175 .leaf .leaf)))))
def g26 : Tree := (.branch 2327793 (.branch 888511 (.branch 623220 (.branch 341224 (.branch 250380 .leaf .leaf) (.branch 74165 .leaf .leaf)) (.branch 196027 (.branch 63484 .leaf .leaf) (.branch 21216 .leaf .leaf))) (.branch 904218 (.branch 357412 (.branch 39325 .leaf .leaf) (.branch 64009 .leaf .leaf)) (.branch 217760 (.branch 142568 .leaf .leaf) (.branch 169013 .leaf .leaf)))) (.branch 1487109 (.branch 956930 (.branch 444992 (.branch 317951 .leaf .leaf) (.branch 340702 .leaf .leaf)) (.branch 427584 (.branch 263823 .leaf .leaf) (.branch 25687 .leaf .leaf))) (.branch 367914 (.branch 77299 (.branch 72046 .leaf .leaf) (.branch 139281 .leaf .leaf)) (.branch 29427 (.branch 27863 .leaf .leaf) (.branch 22287 .leaf .leaf)))))
def g27 : Tree := (.branch 4755907 (.branch 1569688 (.branch 350662 (.branch 123604 (.branch 57980 .leaf .leaf) (.branch 625 .leaf .leaf)) (.branch 314184 (.branch 130465 .leaf .leaf) (.branch 607097 .leaf .leaf))) (.branch 1593903 (.branch 858738 (.branch 58991 .leaf .leaf) (.branch 304215 .leaf .leaf)) (.branch 259233 (.branch 192576 .leaf .leaf) (.branch 794053 .leaf .leaf)))) (.branch 2262559 (.branch 1008735 (.branch 849252 (.branch 605189 .leaf .leaf) (.branch 42795 .leaf .leaf)) (.branch 317509 (.branch 303875 .leaf .leaf) (.branch 913665 .leaf .leaf))) (.branch 903799 (.branch 362037 (.branch 74998 .leaf .leaf) (.branch 66079 .leaf .leaf)) (.branch 59143 (.branch 27210 .leaf .leaf) (.branch 112795 .leaf .leaf)))))
def g28 : Tree := (.branch 7339240 (.branch 2816227 (.branch 1383783 (.branch 496298 (.branch 433990 .leaf .leaf) (.branch 668695 .leaf .leaf)) (.branch 440531 (.branch 92327 .leaf .leaf) (.branch 291863 .leaf .leaf))) (.branch 2749903 (.branch 1523431 (.branch 163985 .leaf .leaf) (.branch 670463 .leaf .leaf)) (.branch 524681 (.branch 333788 .leaf .leaf) (.branch 532797 .leaf .leaf)))) (.branch 2328235 (.branch 1491104 (.branch 416493 (.branch 214382 .leaf .leaf) (.branch 717067 .leaf .leaf)) (.branch 631210 (.branch 201625 .leaf .leaf) (.branch 13039 .leaf .leaf))) (.branch 3492865 (.branch 436877 (.branch 121822 .leaf .leaf) (.branch 1236943 .leaf .leaf)) (.branch 216970 (.branch 141446 .leaf .leaf) (.branch 832780 .leaf .leaf)))))
def g29 : Tree := (.branch 5288309 (.branch 2655367 (.branch 1431128 (.branch 815727 (.branch 15623 .leaf .leaf) (.branch 251170 .leaf .leaf)) (.branch 516130 (.branch 313915 .leaf .leaf) (.branch 303009 .leaf .leaf))) (.branch 1843462 (.branch 1403883 (.branch 629928 .leaf .leaf) (.branch 145847 .leaf .leaf)) (.branch 472787 (.branch 219521 .leaf .leaf) (.branch 104312 .leaf .leaf)))) (.branch 2729962 (.branch 1527864 (.branch 1024478 (.branch 916630 .leaf .leaf) (.branch 75517 .leaf .leaf)) (.branch 357800 (.branch 265891 .leaf .leaf) (.branch 600120 .leaf .leaf))) (.branch 2802552 (.branch 2057102 (.branch 1205385 .leaf .leaf) (.branch 640111 .leaf .leaf)) (.branch 505869 (.branch 121108 .leaf .leaf) (.branch 172159 .leaf .leaf)))))
def g30 : Tree := (.branch 14966256 (.branch 9067705 (.branch 2681546 (.branch 740139 (.branch 467646 .leaf .leaf) (.branch 516773 .leaf .leaf)) (.branch 4703254 (.branch 3495778 .leaf .leaf) (.branch 240867 .leaf .leaf))) (.branch 3618511 (.branch 1010636 (.branch 930787 .leaf .leaf) (.branch 1446611 .leaf .leaf)) (.branch 1750966 (.branch 669878 .leaf .leaf) (.branch 97426 .leaf .leaf)))) (.branch 6331667 (.branch 1892372 (.branch 1533162 (.branch 1382451 .leaf .leaf) (.branch 172975 .leaf .leaf)) (.branch 3094731 (.branch 1847213 .leaf .leaf) (.branch 94265 .leaf .leaf))) (.branch 1277159 (.branch 660416 (.branch 172849 .leaf .leaf) (.branch 238976 .leaf .leaf)) (.branch 308867 (.branch 222326 .leaf .leaf) (.branch 565539 .leaf .leaf)))))
def g31 : Tree := (.branch 10614045 (.branch 6133179 (.branch 2950779 (.branch 1469065 (.branch 509704 .leaf .leaf) (.branch 842088 .leaf .leaf)) (.branch 2424903 (.branch 166895 .leaf .leaf) (.branch 181220 .leaf .leaf))) (.branch 1330018 (.branch 472810 (.branch 149708 .leaf .leaf) (.branch 411944 .leaf .leaf)) (.branch 2524313 (.branch 149124 .leaf .leaf) (.branch 5162 .leaf .leaf)))) (.branch 18273606 (.branch 8110037 (.branch 4276415 (.branch 3949219 .leaf .leaf) (.branch 2725970 .leaf .leaf)) (.branch 8261916 (.branch 4316572 .leaf .leaf) (.branch 1463098 .leaf .leaf))) (.branch 2940535 (.branch 2617524 (.branch 921921 .leaf .leaf) (.branch 82654 .leaf .leaf)) (.branch 4061720 (.branch 882000 .leaf .leaf) (.branch 109434 .leaf .leaf)))))
def g32 : Tree := (.branch 27013714 (.branch 15370901 (.branch 10619713 (.branch 2729922 (.branch 262457 .leaf .leaf) (.branch 153465 .leaf .leaf)) (.branch 3792139 (.branch 2551523 .leaf .leaf) (.branch 725084 .leaf .leaf))) (.branch 6583630 (.branch 4786288 (.branch 223437 .leaf .leaf) (.branch 1654835 .leaf .leaf)) (.branch 2649841 (.branch 2169751 .leaf .leaf) (.branch 62530 .leaf .leaf)))) (.branch 10279945 (.branch 3658122 (.branch 2928233 (.branch 2471222 .leaf .leaf) (.branch 268611 .leaf .leaf)) (.branch 3321891 (.branch 3293745 .leaf .leaf) (.branch 497063 .leaf .leaf))) (.branch 7764433 (.branch 5688852 (.branch 4557060 .leaf .leaf) (.branch 517361 .leaf .leaf)) (.branch 2456375 (.branch 1899767 .leaf .leaf) (.branch 138216 .leaf .leaf)))))
def g33 : Tree := (.branch 8836152 (.branch 6807541 (.branch 6705582 .leaf .leaf) (.branch 1011218 .leaf .leaf)) (.branch 5925764 (.branch 4900896 .leaf .leaf) (.branch 1638273 .leaf (.branch 718601 .leaf .leaf))))
def gaps : Tree := (.branch 26854763 (.branch 8867053 (.branch 3884155 (.branch 1561024 (.branch 526116 g0 g1) (.branch 1219747 g2 g3)) (.branch 2520958 (.branch 1306761 g4 g5) (.branch 1103674 g6 g7))) (.branch 7673273 (.branch 3146898 (.branch 1148486 g8 g9) (.branch 2340974 g10 g11)) (.branch 3730821 (.branch 1901552 g12 g13) (.branch 1891776 g14 (.branch 2058378 g15 g16))))) (.branch 32918042 (.branch 10820524 (.branch 4963491 (.branch 2727584 g17 g18) (.branch 2773148 g19 g20)) (.branch 9166417 (.branch 6245450 g21 g22) (.branch 6813413 g23 g24))) (.branch 33103420 (.branch 10432057 (.branch 6157111 g25 g26) (.branch 8278415 g27 g28)) (.branch 37900538 (.branch 11935615 g29 g30) (.branch 36030150 g31 (.branch 47896667 g32 g33))))))
def off : ℕ := 57379
def sevenWord := field (fastRow Rare7.steps) 7 <<< R152.base 7
set_option maxRecDepth 22000 in
theorem gap_valid : valid gaps=true := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def sparse_check : (((field (fastRow Rare7.steps) 7 <<< R152.base 7) >>> 160000000) ^^^ mask 235077635) &&& mask 235077635=word gaps <<< off := by decide +kernel

end PrimeFourthCover.Eight

namespace PrimeFourthCover.Eight
open Finset PrimeFourthWindows PrimeFourthWindows.Gaps PrimeFourthWindows.SplitCount PrimeFourthBand PrimeFourthRows PrimeFourthChunks FullCountInput
private theorem reach_of_whole {q k : ℕ} (limit : q≤340250525752/240) (yes : (whole weights k).testBit q=true) : Reach k q := by
  apply (row_spec _ _ (sort_nodup _ _) _ _ limit).mp
  change (rows (340250525752/240) primes k).testBit q=true
  rwa [row_reverse _ _ _ limit,rows_whole _ _ _ _ limit]

theorem clipped_reach (K guard b k : ℕ) (base : ℕ → ℕ) (at0 : base 0=0)
    (ds : List ℕ) (same : weights=ds.reverse) (ss : List Shape)
    (compat : compatible K base 1 ds ss=true) (safe : validChain [(guard,0)] ss=true)
    (fits : k≤K ∧ k<(terminal [(guard,0)] ss).length ∧ b≤base k+(slot (terminal [(guard,0)] ss) k).1)
    (q : ℕ) (qb : q<b) (cap : q≤340250525752/240)
    (bit : (field (fastRow ss) k <<< base k).testBit q=true) : Reach k q := by
  have rel := shifted_bit K base at0 ds ss compat guard safe (k:=k) (q:=q) (b:=b) (h:=0) fits.1 fits.2.1 (by simpa using fits.2.2) qb
  simp only [Nat.shiftLeft_zero,Nat.add_zero] at rel
  rw [fastRow_eq,←rel,←same] at bit
  exact reach_of_whole cap bit

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem seven_sound {q : ℕ} (lo : 160000000≤q) (hi : q<395077635)
    (hole : markedGap gaps off (q-160000000)=false) : Reach 7 q :=
  clipped_reach 7 395072441 395077635 7 R152.base (by decide) inputs same Rare7.steps Rare7.aligned Rare7.safe
    (by decide +kernel) q hi (by omega) (complementary gap_valid sparse_check lo (by omega) hole)
end PrimeFourthCover.Eight

namespace PrimeFourthCover.Eight
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 370000000 8 seedList)[8]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem seed_check :
    (seedWord >>> 15976560) &&& ((1 <<< 354023440)-1)=((1 <<< 354023440)-1) := by decide +kernel

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem seed_reach (q : ℕ) (lo : 15976560≤q) (hi : q≤369999999) :
    ∃ T ⊆ seedPrimes.toFinset, T.card=8 ∧ ∑ p ∈ T, W p=q := by
  have bit := ones_on seed_check lo (by omega)
  have word : seedWord=segment 370000000 (whole seedList 8) 0 :=
    table_correct _ _ _ (by decide) (by decide)
  rw [word,segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole 370000000 seedPrimes 8 q (by omega)
  apply (row_spec 370000000 seedPrimes (by decide +kernel) 8 q (by omega)).mp
  rw [raw]
  have ew : W=(fun p : ℕ => p^4/240) := rfl
  simpa only [seedList,ew,zero_mul,zero_add] using wb

theorem base_reach (q : ℕ) (lo : 15976560≤q) (hi : q<370000000) : Reach 8 q := by
  obtain ⟨s,sub,ct,wt⟩ := seed_reach q lo (by omega)
  have ds : seedPrimes.toFinset⊆PrimeFourthRows.primes.toFinset := by rw [primes_explicit];decide +kernel
  exact ⟨s,sub.trans ds,ct,wt⟩
end PrimeFourthCover.Eight

namespace PrimeFourthCover.Eight
open PrimeFourthWindows.Gaps PrimeFourthRows PrimeFourthBand Finset

def legitimate (p d : ℕ) := primeList.contains p && decide (PrimeFourthCover.W p=d)
def inWindow (d q : ℕ) := decide (160000000+d≤q ∧ q<395077635+d ∧ q<2*d)
def usable (q d : ℕ) := inWindow d q && !markedGap gaps off (q-d-160000000)

private theorem add_prime {q p d : ℕ} (legit : legitimate p d=true) (ok : usable q d=true) : Reach 8 q := by
  obtain ⟨inside,w⟩ := Bool.and_eq_true_iff.mp legit
  obtain ⟨range,clean⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l,h,distinct⟩ := of_decide_eq_true range
  have wt := of_decide_eq_true w
  obtain ⟨T,sub,card,total⟩ := seven_sound (q:=q-d) (by omega) (by omega) (by simpa using clean)
  have nonmem : p∉T := by
    intro hit
    have smaller : PrimeFourthCover.W p≤∑ t∈T,PrimeFourthCover.W t := Finset.single_le_sum (fun i _ => Nat.zero_le _) hit
    rw [total,wt] at smaller
    omega
  have pin : p∈PrimeFourthRows.primes.toFinset := by
    rw [primes_explicit,List.mem_toFinset]
    exact List.contains_iff_mem.mp inside
  refine ⟨insert p T,insert_subset pin sub,?_,?_⟩
  · simp [nonmem,card]
  · rw [sum_insert nonmem,total,wt];omega

def checks (lo hi p d : ℕ) (others : List (ℕ×ℕ)) :=
  legitimate p d && (others.all fun z => legitimate z.1 z.2) &&
  decide (160000000+d≤lo ∧ hi<395077635+d ∧ hi<2*d) &&
  visit (fun x => if lo≤x+d ∧ x+d≤hi then others.any (fun z => usable (x+d) z.2) else true)
    gaps (160000000+off)

theorem on_patch {lo hi p d q : ℕ} {others : List (ℕ×ℕ)} (test : checks lo hi p d others=true)
    (low : lo≤q) (high : q≤hi) : Reach 8 q := by
  obtain ⟨⟨⟨leg,all⟩,bounds⟩,checked⟩ := by simpa only [checks,Bool.and_eq_true] using test
  obtain ⟨a,b,c⟩ := of_decide_eq_true bounds
  have win : inWindow d q=true := decide_eq_true ⟨by omega,by omega,by omega⟩
  cases gap : markedGap gaps off (q-d-160000000) with
  | false => exact add_prime leg (by simp [usable,win,gap])
  | true =>
    obtain ⟨offset,hit⟩ := Bool.and_eq_true_iff.mp gap
    have enough := of_decide_eq_true offset
    have yes := visit_sound gaps _ checked hit
    rw [show 160000000+off+(q-d-160000000-off)=q-d by omega,
      show q-d+d=q by omega,if_pos ⟨low,high⟩] at yes
    obtain ⟨z,member,clean⟩ := List.any_eq_true.mp yes
    exact add_prime (List.all_eq_true.mp all z member) clean
def alts0 : List (ℕ×ℕ) := [(461,188188231),(463,191475284),(479,219346552)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c0 : checks 370000000 396356765 467 198178383 alts0=true := by decide +kernel
def alts1 : List (ℕ×ℕ) := [(479,219346552),(491,242166869)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c1 : checks 396356766 468742787 487 234371394 alts1=true := by decide +kernel
def alts2 : List (ℕ×ℕ) := [(491,242166869),(499,258339575),(503,266723142),(509,279679019)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c2 : checks 468742788 546062367 521 307000902 alts2=true := by decide +kernel
def alts3 : List (ℕ×ℕ) := [(509,279679019),(523,311742141)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c3 : checks 546062368 614001803 521 307000902 alts3=true := by decide +kernel
def alts4 : List (ℕ×ℕ) := [(523,311742141),(541,356925699),(557,401060175)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c4 : checks 614001804 746050213 547 373025107 alts4=true := by decide +kernel
def alts5 : List (ℕ×ℕ) := [(557,401060175),(563,418622279),(569,436754938),(571,442928057),(577,461840496),(593,515237580)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c5 : checks 746050214 889776783 587 494699149 alts5=true := by decide +kernel
def alts6 : List (ℕ×ℕ) := [(593,515237580),(599,536408990),(601,543609010),(607,565644440),(613,588343089),(617,603850478),(631,660550758)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c6 : checks 889776784 1006795767 619 611718133 alts6=true := by decide +kernel
def alts7 : List (ℕ×ℕ) := [(631,660550758),(641,703429984),(643,712250315),(647,730139562),(659,785833279)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c7 : checks 1006795768 1152680281 653 757602647 alts7=true := by decide +kernel
def alts8 : List (ℕ×ℕ) := [(659,785833279),(661,795416501),(673,854769496),(677,875272801),(691,949950439)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c8 : checks 1152680282 1301794247 683 906716613 alts8=true := by decide +kernel
def alts9 : List (ℕ×ℕ) := [(691,949950439),(701,1006145595),(719,1113536148)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def c9 : checks 1301794248 1417710523 709 1052867449 alts9=true := by decide +kernel
theorem all_eight {q : ℕ} (large : 15976560≤q) (top : q≤1417710523) : Reach 8 q := by
  by_cases early : q<370000000
  · exact base_reach q large early
  by_cases cutoff0 : q≤396356765
  · exact on_patch c0 (by omega) cutoff0
  by_cases cutoff1 : q≤468742787
  · exact on_patch c1 (by omega) cutoff1
  by_cases cutoff2 : q≤546062367
  · exact on_patch c2 (by omega) cutoff2
  by_cases cutoff3 : q≤614001803
  · exact on_patch c3 (by omega) cutoff3
  by_cases cutoff4 : q≤746050213
  · exact on_patch c4 (by omega) cutoff4
  by_cases cutoff5 : q≤889776783
  · exact on_patch c5 (by omega) cutoff5
  by_cases cutoff6 : q≤1006795767
  · exact on_patch c6 (by omega) cutoff6
  by_cases cutoff7 : q≤1152680281
  · exact on_patch c7 (by omega) cutoff7
  by_cases cutoff8 : q≤1301794247
  · exact on_patch c8 (by omega) cutoff8
  exact on_patch c9 (by omega) top
end PrimeFourthCover.Eight

namespace Pure8
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([15959719,15967518])
def s2 := mk 61 ([15948006,15959770,15967518])
def s3 := mk 119 ([15933880,15948115,15959828,15967518])
def s4 := mk 348 ([15913896,15934218,15948402,15960057,15967518])
def s5 := mk 543 ([15881562,15914429,15934700,15948826,15960252,15967518])
def s6 := mk 1166 ([15832239,15882718,15915534,15935747,15949644,15960875,15967518])
def s7 := mk 2947 ([15777495,15835176,15885604,15918362,15938346,15952048,15962656,15967518])
def s8 := mk 3848 ([15697380,15781333,15838963,15889333,15921862,15941651,15954730,15963557,15967518])
def s9 := mk 7809 ([15599307,15705179,15789081,15846653,15896794,15929128,15948294,15959592,15967518,0])
def s10 := mk 11774 ([15492755,15611071,15716892,15800736,15858079,15908025,15939736,15957121,15967518,0,0])
def s11 := mk 14245 ([15344708,15506990,15625255,15731018,15814633,15871781,15921104,15951034,15967518,0,0,0])
def s12 := mk 20332 ([15167297,15365030,15527261,15645468,15751002,15834422,15890947,15938489,15967518] ++ List.replicate 4 0)
def s13 := mk 32877 ([14938748,15200164,15397846,15560019,15677997,15783336,15866133,15920877,15967518] ++ List.replicate 5 0)
def s14 := mk 50489 ([14620365,14989227,15250592,15448216,15610160,15727943,15832659,15913675,15967518] ++ List.replicate 6 0)
def s15 := mk 57691 ([14244471,14678046,15046857,15308164,15505559,15667308,15784468,15887403,15967518] ++ List.replicate 7 0)
def s16 := mk 83963 ([13859472,14328424,14761948,15130701,15391779,15588979,15750105,15865484,15967518] ++ List.replicate 8 0)
def s17 := mk 105882 ([13419189,13965344,14434245,14867711,15236235,15497118,15693695,15853040,15967518] ++ List.replicate 9 0)
def s18 := mk 118326 ([12949356,13537505,14083609,14552452,14985689,15354018,15614278,15809074,15967518] ++ List.replicate 10 0)
def s19 := mk 162292 ([12432284,13111638,13699736,14245782,14714396,15147438,15515144,15773623,15967518] ++ List.replicate 11 0)
def s20 := mk 197743 ([11546091,12630017,13309320,13897360,14443177,14911596,15344015,15709940,15967518] ++ List.replicate 12 0)
def s21 := mk 261426 ([10580434,11807507,12891382,13570627,14158438,14704060,15171856,15602494,15967518] ++ List.replicate 13 0)
def s22 := mk 368872 ([9481492,10949296,12176318,13260135,13939151,14526767,15071766,15537781,15967518] ++ List.replicate 14 0)
def s23 := mk 433585 ([8359656,9915067,11382820,12609784,13693372,14372193,14959186,15502404,15967518] ++ List.replicate 15 0)
def s24 := mk 468962 ([6774933,8828608,10383968,11851663,13078398,14161791,14839989,15425201,15967518] ++ List.replicate 16 0)
def s25 := mk 546165 ([5154908,7321088,9374712,10930014,12397480,13624020,14706790,15383207,15967518] ++ List.replicate 17 0)
def s26 := mk 588159 ([3211512,5743057,7909186,9962752,11517825,12985096,14211013,15292002,15967518] ++ List.replicate 18 0)
def s27 := mk 679364 ([949577,3890866,6422360,8588431,10641768,12196646,13663294,14887430,15967518] ++ List.replicate 19 0)
def s28 := mk 1083936 ([0,2033503,4974741,7506177,9672019,11725161,13279416,14744283,15967518] ++ List.replicate 20 0)
def s29 := mk 1227083 ([0,19768,3260525,6201705,8732912,10898559,12951078,14503552,15967518] ++ List.replicate 21 0)
def s30 := mk 1467814 ([0,0,1487521,4728220,7669171,10200183,12365207,14415945,15967518] ++ List.replicate 22 0)
def s31 := mk 1555421 ([0,0,0,3042823,6283293,9224049,11754438,13917681,15967518] ++ List.replicate 23 0)
def s32 := mk 2053685 ([0,0,0,1364237,5096160,8336435,11276568,13805176,15967518] ++ List.replicate 24 0)
def s33 := mk 2166190 (List.replicate 4 0 ++ [3530079,7261807,10501459,13439811,15967518] ++ List.replicate 25 0)
def s34 := mk 2531555 (List.replicate 4 0 ++ [1784027,6061091,9792196,13030067,15967518] ++ List.replicate 26 0)
def s35 := mk 2941299 (List.replicate 4 0 ++ [253313,4724783,9001224,12730548,15967518] ++ List.replicate 27 0)
def s36 := mk 3240818 (List.replicate 5 0 ++ [3493588,7964435,12239095,15967518] ++ List.replicate 28 0)
def s37 := mk 3732271 (List.replicate 5 0 ++ [1680595,7224693,11693759,15967518] ++ List.replicate 29 0)
def s38 := mk 4277607 (List.replicate 5 0 ++ [177002,5957036,11499353,15967518] ++ List.replicate 30 0)
def s39 := mk 4472013 (List.replicate 6 0 ++ [4647849,10426102,15967518] ++ List.replicate 31 0)
def s40 := mk 5545264 (List.replicate 6 0 ++ [3917536,10190166,15967518] ++ List.replicate 32 0)
def s41 := mk 5781200 (List.replicate 6 0 ++ [3164406,9695789,15967518] ++ List.replicate 33 0)
def s42 := mk 6275577 (List.replicate 6 0 ++ [1181152,9437036,15967518] ++ List.replicate 34 0)
def s43 := mk 6534330 (List.replicate 7 0 ++ [7712535,15967518] ++ List.replicate 35 0)
def s44 := mk 8258831 (List.replicate 7 0 ++ [5667310,15967518] ++ List.replicate 36 0)
def s45 := mk 10304056 (List.replicate 7 0 ++ [4907875,15967518] ++ List.replicate 37 0)
def s46 := mk 11063491 (List.replicate 7 0 ++ [4512789,15967518] ++ List.replicate 38 0)
def s47 := mk 11458577 (List.replicate 7 0 ++ [3690968,15967518] ++ List.replicate 39 0)
def s48 := mk 12280398 (List.replicate 7 0 ++ [2376330,15967518] ++ List.replicate 40 0)
def s49 := mk 13595036 (List.replicate 7 0 ++ [1915522,15967518] ++ List.replicate 41 0)
def s50 := mk 14055844 (List.replicate 8 0 ++ [15967518] ++ List.replicate 42 0)
def s51 := mk 16538025 (List.replicate 8 0 ++ [15967518] ++ List.replicate 43 0)
def s52 := mk 18176960 (List.replicate 8 0 ++ [15967518] ++ List.replicate 44 0)
def s53 := mk 19934794 (List.replicate 8 0 ++ [15967518] ++ List.replicate 45 0)
def s54 := mk 21817143 (List.replicate 8 0 ++ [15967518] ++ List.replicate 46 0)
def s55 := mk 22473252 (List.replicate 8 0 ++ [15967518] ++ List.replicate 47 0)
def s56 := mk 24530581 (List.replicate 8 0 ++ [15967518] ++ List.replicate 48 0)
def s57 := mk 25978498 (List.replicate 8 0 ++ [15967518] ++ List.replicate 49 0)
def s58 := mk 26726033 (List.replicate 8 0 ++ [15967518] ++ List.replicate 50 0)
def s59 := mk 30708545 (List.replicate 8 0 ++ [15967518] ++ List.replicate 51 0)
def s60 := mk 37011975 (List.replicate 8 0 ++ [15967518] ++ List.replicate 52 0)
def s61 := mk 38978966 (List.replicate 8 0 ++ [15967518] ++ List.replicate 53 0)
def s62 := mk 39991354 (List.replicate 8 0 ++ [15967518] ++ List.replicate 54 0)
def s63 := mk 42075163 (List.replicate 8 0 ++ [15967518] ++ List.replicate 55 0)
def s64 := mk 50015053 (List.replicate 8 0 ++ [15967518] ++ List.replicate 56 0)
def s65 := mk 53741324 (List.replicate 8 0 ++ [15967518] ++ List.replicate 57 0)
def s66 := mk 60409697 (List.replicate 8 0 ++ [15967518] ++ List.replicate 58 0)
def s67 := mk 61814515 (List.replicate 8 0 ++ [15967518] ++ List.replicate 59 0)
def s68 := mk 64697512 (List.replicate 8 0 ++ [15967518] ++ List.replicate 60 0)
def s69 := mk 69209634 (List.replicate 8 0 ++ [15967518] ++ List.replicate 61 0)
def s70 := mk 75588028 (List.replicate 8 0 ++ [15967518] ++ List.replicate 62 0)
def s71 := mk 80653661 (List.replicate 8 0 ++ [15967518] ++ List.replicate 63 0)
def s72 := mk 85969737 (List.replicate 8 0 ++ [15967518] ++ List.replicate 64 0)
def s73 := mk 89656928 (List.replicate 8 0 ++ [15967518] ++ List.replicate 65 0)
def s74 := mk 95408521 (List.replicate 8 0 ++ [15967518] ++ List.replicate 66 0)
def s75 := mk 103502487 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s76 := mk 107737340 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s77 := mk 116595554 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s78 := mk 128423603 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s79 := mk 130893217 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s80 := mk 143779788 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s81 := mk 146467188 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s82 := mk 154755766 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s83 := mk 160473625 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s84 := mk 169345680 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s85 := mk 181741270 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s86 := mk 188188231 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s87 := mk 191475284 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s88 := mk 198178383 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s89 := mk 219346552 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s90 := mk 234371394 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s91 := mk 242166869 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s92 := mk 258339575 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s93 := mk 266723142 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s94 := mk 279679019 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s95 := mk 307000902 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s96 := mk 311742141 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s97 := mk 356925699 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s98 := mk 373025107 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s99 := mk 401060175 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s100 := mk 418622279 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s101 := mk 436754938 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s102 := mk 442928057 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s103 := mk 461840496 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s104 := mk 494699149 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s105 := mk 515237580 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s106 := mk 536408990 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s107 := mk 543609010 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s108 := mk 565644440 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s109 := mk 588343089 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s110 := mk 603850478 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s111 := mk 611718133 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s112 := mk 660550758 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s113 := mk 703429984 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s114 := mk 712250315 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s115 := mk 730139562 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s116 := mk 757602647 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s117 := mk 785833279 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s118 := mk 795416501 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s119 := mk 854769496 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s120 := mk 875272801 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s121 := mk 906716613 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s122 := mk 949950439 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s123 := mk 1006145595 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s124 := mk 1052867449 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s125 := mk 1113536148 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s126 := mk 1163928766 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s127 := mk 1202831123 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s128 := mk 1242700611 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s129 := mk 1269825410 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s130 := mk 1325404700 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s131 := mk 1368271485 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def s132 := mk 1397421386 (List.replicate 8 0 ++ [15967518] ++ List.replicate 67 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(15967518,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 75 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 75 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 75 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 75 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 75 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 75 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 75 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 75 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 75 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 75 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 75 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 75 base 73 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 75 base 76 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 75 base 76 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 75 base 76 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 75 base 76 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 75 base 76 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 75 base 76 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 75 base 76 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 75 base 76 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 75 base 76 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 75 base 76 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 75 base 76 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 75 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 75 base 76 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 75 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 75 base 76 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 75 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 75 base 76 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 75 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 75 base 76 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 75 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 75 base 76 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 75 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 75 base 76 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 75 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 75 base 76 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 75 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 75 base 76 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 75 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 75 base 73 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 75 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 75 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 75 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 75 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 75 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 75 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 75 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 75 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 75 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 75 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 75 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 75 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 75 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 75 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 75 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 75 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 75 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 75 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 75 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 75 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 75 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 75 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 75 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(15967518,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(15967518,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(15967518,0)] steps=true := both1.2
end Pure8

namespace Pure8
open PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
def population : {n : ℕ // ones 15967518 (answerWord steps 8 15967518)=n} := ⟨15227454,by decide +kernel⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count89 : PrimeFourthCover.missed 89=749106 := by
  have result := bounded_count (r:=89) (b:=15976560) (k:=8) (h:=0) (K:=75) base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-base 8=15967518 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count153 : PrimeFourthCover.missed 153=749108 := by
  have result := bounded_count (r:=153) (b:=15976560) (k:=8) (h:=2) (K:=75) base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-base 8=15967518 by decide +kernel,population.property] at result
  exact result
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem count234 : PrimeFourthCover.missed 234=749108 := by
  have result := bounded_count (r:=234) (b:=15976560) (k:=8) (h:=2) (K:=75) base (by decide) steps
    15967518 aligned safe (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (fun _ a c => PrimeFourthCover.Eight.all_eight a c)
  rw [show 15976560-base 8=15967518 by decide +kernel,population.property] at result
  exact result
end Pure8

namespace PrimeFourthUniversal.Compact
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
def sums : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680, 1503467020, 1620062574, 1748486177, 1879379394, 2023159182, 2169626370, 2324382136, 2484855761, 2654201441, 2835942711, 3024130942, 3215606226, 3413784609, 3633131161, 3867502555, 4109669424, 4368008999, 4634732141, 4914411160, 5221412062, 5533154203, 5890079902, 6263105009, 6664165184, 7082787463, 7519542401, 7962470458, 8424310954, 8919010103, 9434247683, 9970656673, 10514265683, 11079910123, 11668253212, 12272103690, 12883821823, 13544372581, 14247802565, 14960052880, 15690192442, 16447795089, 17233628368, 18029044869, 18883814365, 19759087166, 20665803779, 21615754218, 22621899813, 23674767262, 24788303410, 25952232176, 27155063299, 28397763910, 29667589320, 30992994020, 32361265505, 33758686891]
def base (t : ℕ) := sums[t]?.getD 0
def width (k b i j : ℕ) := if j≤k ∧ i+k-j≤132 then b-(base j+(base (i+k-j)-base i)) else 0
def build (k b : ℕ) : List Shape := inputs.zipIdx.map fun (d,i) =>
  (List.range (min (i+1) 75+1)).map fun j =>
    (width k b (i+1) j, if j=0 then 0 else d-(inputs[j-1]?.getD 0))
def guard (k b : ℕ) := b-base k

theorem single {r b k h : ℕ} (at0 : base 0=0)
    (al : compatible 75 base 1 inputs (build k b)=true)
    (v : validChain [(guard k b,0)] (build k b)=true)
    (selection : solo r k h (b+h) 75 base=true) (opt : (k,h)∈options r)
    (fits : k<(terminal [(guard k b,0)] (build k b)).length ∧ b+h≤base k+h+(slot (terminal [(guard k b,0)] (build k b)) k).1)
    (rlo : 0<r) (small : r<240) (lim : 240*(b+h)+r≤340250525752)
    (above : ∀ q, b≤q → q≤1417710523 → Reach k q) :
    missed r=b+h-ones (b-base k) (answerWord (build k b) k (b-base k)) :=
  bounded_count base at0 _ _ al v selection opt fits rlo small lim above
end PrimeFourthUniversal.Compact

namespace PrimeFourthUniversal.Cross
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide PrimeFourthWindows FullCountInput
open scoped Classical
def readWord (k b : ℕ) := field (fastRow (Compact.build k b)) k <<< Compact.base k
def certified (k b : ℕ) : Prop :=
  compatible 75 Compact.base 1 inputs (Compact.build k b)=true ∧
  validChain [(Compact.guard k b,0)] (Compact.build k b)=true ∧ k≤75 ∧
  k<(terminal [(Compact.guard k b,0)] (Compact.build k b)).length ∧
  b≤Compact.base k+(slot (terminal [(Compact.guard k b,0)] (Compact.build k b)) k).1
instance (k b : ℕ) : Decidable (certified k b) := by unfold certified;infer_instance

private theorem read_general (base : ℕ → ℕ) (at0 : base 0=0) (ds : List ℕ) (ss : List Shape) (K guard k b q : ℕ)
    (a : compatible K base 1 ds ss=true) (v : validChain [(guard,0)] ss=true) (size : k≤K)
    (len : k<(terminal [(guard,0)] ss).length) (width : b≤base k+(slot (terminal [(guard,0)] ss) k).1) (low : q<b) :
    (field (fastRow ss) k <<< base k).testBit q=(whole ds.reverse k).testBit q := by
  have e := shifted_bit K base at0 ds ss a guard v (k:=k) (q:=q) (b:=b) (h:=0) size len (by simpa using width) low
  simp only [Nat.shiftLeft_zero,Nat.add_zero,fastRow_eq] at e ⊢
  exact e.symm

theorem read_bit {k b : ℕ} (cert : certified k b) (q : ℕ) (low : q<b) :
    (readWord k b).testBit q=(whole weights k).testBit q := by
  obtain ⟨a,v,size,len,width⟩ := cert
  rw [same]
  exact read_general Compact.base (by decide) inputs (Compact.build k b) 75 (Compact.guard k b) k b q a v size len width low

def both (j k b : ℕ) := capWord (readWord j b ||| readWord k b) b

theorem counted {j k r b : ℕ} (lo : certified j b) (hi : certified k b)
    (o : options r=[(j,0),(k,0)]) (rpos : 0<r) (small : r<240)
    (cap : 240*(b-1)+r≤340250525752) (width : b≤1417710524)
    (tail : ∀ q,b≤q → 240*q+r≤340250525752 → Reach k q) :
    missed r=b-ones b (both j k b) := by
  have bits (q : ℕ) (qb : q<b) : OMA.S_oeis_a121571.Rep (240*q+r) ↔ (both j k b).testBit q=true := by
    rw [option_whole small (by omega),o,both,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qb,Bool.and_true,Nat.testBit_or,read_bit lo q qb,read_bit hi q qb,Bool.or_eq_true]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨i,s,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,hit⟩
      · exact Or.inl (by simpa using hit)
      · exact Or.inr (by simpa using hit)
    · rintro (l|h)
      · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using l⟩
      · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using h⟩
  have sz : both j k b<2^b := by
    rw [both,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have tally := count_word (P:=fun q => OMA.S_oeis_a121571.Rep (240*q+r)) b 0 (both j k b)
    (by simpa using sz) (by omega) (fun q qb => by simpa using bits q qb)
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧
      ¬OMA.S_oeis_a121571.Rep (240*q+r)))=(range b).filter (fun q => ¬OMA.S_oeis_a121571.Rep (240*q+r)) := by
    ext q; simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨_,limit,_,no⟩
      refine ⟨?_,no⟩
      by_contra! high
      exact no (from_reach (k:=k) (h:=0) small limit (by simp [o]) (by omega) (by simpa using tail q high limit))
    · rintro ⟨low,no⟩;exact ⟨by omega,by omega,by omega,no⟩
  unfold missed
  rw [eq];simpa only [Nat.sub_zero] using tally
end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide

abbrev Block := ℕ×ℕ
def probe (s : ℕ) (v : Block) (i : ℕ) := if i < s then v.1.testBit i else v.2.testBit (i-s)
def move (w d x : ℕ) := if d < w then capWord x (w-d) <<< d else 0
def upperMove (s w d : ℕ) (v : Block) :=
  if s ≤ d then move w (d-s) v.1 else
    unionWord (capWord ((capWord v.1 s) >>> (s-d)) w) (move w d v.2)
def blockStep (s w d : ℕ) (a v : Block) : Block :=
  (unionWord a.1 (move s d v.1),unionWord a.2 (upperMove s w d v))

theorem cap_bit (x w i : ℕ) : (capWord x w).testBit i=(x.testBit i && decide (i < w)) := by
  rw [cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one]

theorem move_bit (w d x i : ℕ) (lo : i < w) : (move w d x).testBit i=(decide (d ≤ i) && x.testBit (i-d)) := by
  by_cases small : d < w
  · rw [move,if_pos small,Nat.testBit_shiftLeft,cap_bit]
    by_cases yes : d ≤ i
    · simp [yes,show i-d < w-d by omega]
    · simp [yes]
  · simp [move,small,show ¬d ≤ i by omega]

theorem step_bit (s w d : ℕ) (a v : Block) (i : ℕ) (small : i < s+w) (half : w ≤ s) :
    probe s (blockStep s w d a v) i=(probe s a i || (decide (d ≤ i) && probe s v (i-d))) := by
  by_cases first : i < s
  · have left : i-d < s := by omega
    simp only [probe,if_pos first,if_pos left,blockStep,unionWord_eq,Nat.testBit_or,move_bit _ _ _ _ first]
  · have ix : i-s < w := by omega
    simp only [probe,if_neg first,blockStep,unionWord_eq,Nat.testBit_or]
    congr 1
    unfold upperMove
    by_cases big : s ≤ d
    · rw [if_pos big,move_bit _ _ _ _ ix,if_pos (by omega : i-d < s),show i-s-(d-s)=i-d by omega]
      have same : (d-s ≤ i-s) ↔ d ≤ i := by omega
      simp only [same]
    · rw [if_neg big,unionWord_eq,Nat.testBit_or,cap_bit,Nat.testBit_shiftRight,cap_bit,move_bit _ _ _ _ ix]
      have base : s-d+(i-s)=i-d := by omega
      rw [base]
      by_cases clear : i-d < s
      · simp [clear,ix,show ¬d ≤ i-s by omega,show d ≤ i by omega]
      · simp [clear,ix,show d ≤ i-s by omega,show d ≤ i by omega,show i-s-d=i-d-s by omega]

def table (s w K : ℕ) (ds : List ℕ) : List Block :=
  ds.foldr (fun d old => old.zipWith (blockStep s w d) ((0,0)::old)) ((1,0)::List.replicate K (0,0))
theorem table_size (s w K : ℕ) (ds : List ℕ) : (table s w K ds).length=K+1 := by
  induction ds with
  | nil => simp [table]
  | cons d ds ih => change (List.zipWith _ (table s w K ds) (_::table s w K ds)).length=_;simp [ih]

theorem table_bit {s w K k i : ℕ} (sp : 0 < s) (half : w ≤ s) (small : i < s+w) (size : k ≤ K) (ds : List ℕ) :
    probe s ((table s w K ds)[k]?.getD (0,0)) i=(whole ds k).testBit i := by
  induction ds generalizing k i with
  | nil =>
    cases k with
    | zero =>
      by_cases h : i < s
      · simp [table,whole,probe,h]
      · have z : (1:ℕ).testBit i=false := Bool.eq_false_iff.mpr (fun t => (by omega : i≠0) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp t))
        simp [table,whole,probe,h,z]
    | succ k => simp [table,whole,probe,List.getElem?_replicate,show k < K by omega]
  | cons d ds ih =>
    let old := table s w K ds
    have l : old.length=K+1 := table_size _ _ _ _
    change probe s ((old.zipWith (blockStep s w d) ((0,0)::old))[k]?.getD (0,0)) i=_
    rw [List.getElem?_eq_getElem (by simp [l];omega),Option.getD_some,List.getElem_zipWith]
    rw [step_bit _ _ _ _ _ _ small half]
    have eq (j : ℕ) (hj : j ≤ K) (t : ℕ) (ht : t < s+w) : probe s old[j] t=(whole ds j).testBit t := by
      have e := ih ht hj
      change probe s (old[j]?.getD (0,0)) t=_ at e
      rwa [List.getElem?_eq_getElem (by omega),Option.getD_some] at e
    rw [eq _ size _ small]
    cases k with
    | zero => simp [whole,probe]
    | succ k =>
      simp only [List.getElem_cons_succ,whole,Nat.testBit_or,Nat.testBit_shiftLeft]
      rw [eq _ (by omega) _ (by omega)]
end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount FullCountInput PrimeFourthBand

theorem cap_fit (x w : ℕ) : capWord x w < 2^w := by
  rw [cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem add_pop {x l h s w : ℕ} (size : s+w < 4294967295) (fits : x < 2^(s+w))
    (lf : l < 2^s) (hf : h < 2^w)
    (before : ∀ i, i < s → x.testBit i=l.testBit i)
    (after : ∀ i, i < w → x.testBit (s+i)=h.testBit i) :
    ones (s+w) x=ones s l+ones w h := by
  have eq : x=l ||| (h <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i < s
    · simp [show ¬s ≤ i by omega,before i small]
    · have z := Nat.testBit_lt_two_pow (lf.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s ≤ i)))
      simp only [z,Bool.false_or,decide_eq_true (by omega : s ≤ i),Bool.true_and]
      by_cases wi : i-s < w
      · simpa only [show s+(i-s)=i by omega] using after _ wi
      · rw [Nat.testBit_lt_two_pow (fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s+w ≤ i))),
          Nat.testBit_lt_two_pow (hf.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i-s)))]
  rw [ones_eq (s+w) x fits size,ones_eq s l lf (by omega),ones_eq w h hf (by omega),eq,pop_separate,pop_shift]
  intro i lit
  have small : i < s := by
    by_contra! bad
    have f := Nat.testBit_lt_two_pow (lf.trans_le (Nat.pow_le_pow_right (by decide) bad))
    simp [f] at lit
  simp [Nat.testBit_shiftLeft,show ¬s ≤ i by omega]

def rawLow (j s w : ℕ) := (table s w j inputs.reverse)[j]?.getD (0,0)
def firstPart (j s w : ℕ) := capWord (rawLow j s w).1 s
def lastPart (j k b s w : ℕ) := capWord ((rawLow j s w).2 ||| field (fastRow (Compact.build k b)) k) w

theorem components {j k b s w : ℕ} (sz : s+w=b) (sp : 0 < s) (half : w ≤ s) (end_ : b < 4294967295)
    (base : Compact.base k=s) (cj : certified j b) :
    ones b (both j k b)=ones s (firstPart j s w)+ones w (lastPart j k b s w) := by
  have lowbit (q : ℕ) (lt : q < b) : (readWord j b).testBit q=probe s (rawLow j s w) q := by
    rw [read_bit cj _ lt,same]
    exact (table_bit sp half (by omega) (le_refl j) inputs.reverse).symm
  have maskbit (q : ℕ) (lt : q < b) : (both j k b).testBit q=
      ((readWord j b).testBit q || (readWord k b).testBit q) := by simp [both,cap_bit,lt,Nat.testBit_or]
  have underlying : ones (s+w) (both j k b)=ones s (firstPart j s w)+ones w (lastPart j k b s w) := by
    apply add_pop (by omega) (by rw [sz];exact cap_fit _ _) (cap_fit _ _) (cap_fit _ _)
    · intro i lo
      rw [maskbit i (by omega),lowbit i (by omega)]
      change (_ || (_ <<< Compact.base k).testBit i)=(capWord _ s).testBit i
      rw [base,Nat.testBit_shiftLeft,cap_bit]
      simp [probe,lo,show ¬s ≤ i by omega]
    · intro i hi
      rw [maskbit (s+i) (by omega),lowbit (s+i) (by omega)]
      change (_ || (_ <<< Compact.base k).testBit (s+i))=(capWord _ w).testBit i
      rw [base,Nat.testBit_shiftLeft,cap_bit,Nat.testBit_or]
      simp [probe,hi,show ¬s+i < s by omega]
  simpa only [sz] using underlying
end PrimeFourthUniversal.Cross

open Finset
namespace PrimeFourthUniversal
open PrimeFourthCover PrimeFourthRows
open scoped Classical

private theorem opts {r : ℕ} (a : 81≤r) (b : r≤89) :
    options (r+145)=(options r).map (fun z => (z.1,z.2+2)) := by
  have table : ∀ j : Fin 9, options (81+j.val+145)=(options (81+j.val)).map (fun z => (z.1,z.2+2)) := by decide +kernel
  have e : 81+(r-81)=r := by omega
  simpa only [e] using table ⟨r-81,by omega⟩

theorem transfer {r q : ℕ} (a : 81≤r) (b : r≤89) (cap : 240*q+(r+145)≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+(r+145)) ↔ 2≤q ∧ OMA.S_oeis_a121571.Rep (240*(q-2)+r) := by
  rw [option_rows (by omega) cap,opts a b,option_rows (by omega) (by omega)]
  constructor
  · rintro ⟨k,s,mem,fit,bit⟩
    obtain ⟨⟨i,h⟩,hi,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨by omega,i,h,hi,by omega,by simpa only [show q-2-h=q-(h+2) by omega] using bit⟩
  · rintro ⟨large,k,h,mem,fit,bit⟩
    refine ⟨k,h+2,List.mem_map.mpr ⟨(k,h),mem,rfl⟩,by omega,?_⟩
    simpa only [show q-(h+2)=q-2-h by omega] using bit

theorem pair_count {r : ℕ} (a : 81≤r) (b : r≤89)
    (edge : ∀ q : ℕ, 240*q+r≤340250525752 → 340250525752<240*(q+2)+(r+145) →
      OMA.S_oeis_a121571.Rep (240*q+r)) : missed (r+145)=missed r+2 := by
  let cut (s : ℕ) := (range (340250525752/240+1)).filter (fun q => 240*q+s≤340250525752 ∧
    0<240*q+s ∧ ¬OMA.S_oeis_a121571.Rep (240*q+s))
  let early : Finset ℕ := {0,1}
  have eq : cut (r+145)=((cut r).image fun q => q+2) ∪ early := by
    ext q
    simp only [cut,mem_filter,mem_range,mem_union,mem_image,early,mem_insert,mem_singleton]
    constructor
    · rintro ⟨bound,max,pos,miss⟩
      by_cases small : q<2
      · exact Or.inr (by omega)
      · left
        refine ⟨q-2,⟨by omega,by omega,by omega,?_⟩,by omega⟩
        intro found
        exact miss ((transfer a b max).mpr ⟨by omega,found⟩)
    · rintro (⟨u,⟨bound,cap,pos,no⟩,rfl⟩|short)
      · have room : 240*(u+2)+(r+145)≤340250525752 := by by_contra! fail;exact no (edge _ cap fail)
        refine ⟨by omega,room,by omega,?_⟩
        intro found
        exact no (by simpa using ((transfer a b room).mp found).2)
      · have ql : q<2 := by omega
        have enough : 240*q+(r+145)≤340250525752 := by omega
        exact ⟨by omega,enough,by omega,fun h => by have := ((transfer a b enough).mp h).1;omega⟩
  have dis : Disjoint ((cut r).image fun q => q+2) early := by
    rw [Finset.disjoint_left]
    intro q seen small
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp seen
    simp [early] at small
  change (cut (r+145)).card=(cut r).card+2
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (by intro i j h;exact Nat.add_right_cancel h)]
  rfl
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthCover
private theorem hit81_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+81) := by
  refine ⟨([2, 7, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 67, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 193, 197, 199, 211, 223, 227, 229, 233, 251, 257, 263, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit81_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+81) := by
  refine ⟨([2, 7, 11, 13, 19, 23, 29, 37, 41, 47, 53, 59, 67, 71, 73, 79, 83, 89, 101, 103, 107, 113, 127, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit82_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+82) := by
  refine ⟨([2, 7, 11, 13, 17, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 151, 157, 167, 173, 179, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit82_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+82) := by
  refine ⟨([2, 7, 11, 13, 17, 29, 31, 37, 43, 47, 53, 59, 67, 71, 73, 79, 83, 101, 103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 167, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit83_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+83) := by
  refine ⟨([2, 7, 11, 13, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 223, 229, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit83_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+83) := by
  refine ⟨([2, 7, 11, 13, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 83, 97, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit84_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+84) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 67, 71, 73, 83, 89, 97, 101, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit84_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+84) := by
  refine ⟨([2, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 103, 107, 113, 127, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit85_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+85) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 53, 59, 67, 71, 73, 79, 83, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit85_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+85) := by
  refine ⟨([2, 7, 11, 13, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit86_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+86) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit86_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+86) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 293, 307, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit87_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+87) := by
  refine ⟨([3, 31, 307, 311, 313, 461, 719] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit87_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+87) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 307, 311, 313, 337, 347, 349, 353, 359, 367, 373, 379, 383, 401, 409, 419] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit88_1417710521 : OMA.S_oeis_a121571.Rep (240*1417710521+88) := by
  refine ⟨([3, 23, 41, 101, 107, 421, 509, 701] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit88_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+88) := by
  refine ⟨([3, 17, 163, 347, 373, 521, 557, 607] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit88_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+88) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 347, 349, 353, 373, 383, 389, 397, 401, 409, 419] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit89_1417710521 : OMA.S_oeis_a121571.Rep (240*1417710521+89) := by
  refine ⟨([3, 19, 29, 191, 379, 433, 443, 521, 643] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit89_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+89) := by
  refine ⟨([3, 11, 73, 137, 197, 439, 443, 479, 677] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit89_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+89) := by
  refine ⟨([3, 41, 59, 89, 197, 283, 439, 509, 691] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
theorem pair81 : missed 226=missed 81+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit81_1417710522
  · exact hit81_1417710523
theorem pair82 : missed 227=missed 82+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit82_1417710522
  · exact hit82_1417710523
theorem pair83 : missed 228=missed 83+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit83_1417710522
  · exact hit83_1417710523
theorem pair84 : missed 229=missed 84+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit84_1417710522
  · exact hit84_1417710523
theorem pair85 : missed 230=missed 85+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit85_1417710522
  · exact hit85_1417710523
theorem pair86 : missed 231=missed 86+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit86_1417710522
  · exact hit86_1417710523
theorem pair87 : missed 232=missed 87+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit87_1417710522
  · exact hit87_1417710523
theorem pair88 : missed 233=missed 88+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710521 ∨ q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl|rfl
  · exact hit88_1417710521
  · exact hit88_1417710522
  · exact hit88_1417710523
theorem pair89 : missed 234=missed 89+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710521 ∨ q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl|rfl
  · exact hit89_1417710521
  · exact hit89_1417710522
  · exact hit89_1417710523
end PrimeFourthUniversal

namespace PrimeFourthCover.SlimLower7
open PrimeFourthRows PrimeFourthBand PrimeFourthWide PrimeFourthChunks PrimeFourthWindows Finset
open PrimeFourthUniversal.Cross (cap_bit)
def maxQ : ℕ := 170000000
def ps := (primeList.filter (fun p => decide (PrimeFourthCover.W p < maxQ))).reverse
def sixTable := tableWide maxQ 6 (ps.map PrimeFourthCover.W)
def baseWord (k : ℕ) := sixTable[k]?.getD 0

theorem base_sound {k q : ℕ} (n : k ≤ 6) (small : q < maxQ) (hit : (baseWord k).testBit q=true) : Reach k q := by
  have sub : ps.toFinset⊆primes.toFinset := by rw [primes_explicit];decide +kernel
  unfold baseWord sixTable at hit
  rw [table_correct _ _ _ (by decide) n,segment_bit] at hit
  have bit := (Bool.and_eq_true_iff.mp hit).2
  have rep := row_spec maxQ ps (by decide +kernel) k q small.le
  rw [rows_whole _ _ _ _ small.le] at rep
  have wm : PrimeFourthCover.W = (fun p : ℕ => p^4/240) := rfl
  obtain ⟨T,st,card,weight⟩ := rep.mp (by simpa only [zero_mul,zero_add,wm] using bit)
  exact ⟨T,st.trans sub,card,weight⟩

abbrev Tile := ℕ×List ℕ
def valid (lo hi : ℕ) (v : Tile) :=
  let f:=v.2.toFinset
  decide (f.card=v.2.length ∧ 1 ≤ v.2.length ∧ v.2.length ≤ 7 ∧ (∑ p∈f,PrimeFourthCover.W p)=v.1 ∧
    f⊆primeList.toFinset ∧ v.1 ≤ lo ∧ hi-v.1 < maxQ) && v.2.all (fun p => decide (hi-v.1 < PrimeFourthCover.W p))
def part (lo w : ℕ) (v : Tile) := capWord (baseWord (7-v.2.length) >>> (lo-v.1)) w
def layer (lo w : ℕ) : List Tile → ℕ
  | [] => 0
  | v::vs => part lo w v ||| layer lo w vs
def rescue (lo : ℕ) : Option ℕ → ℕ
  | none => 0
  | some t => if lo ≤ t then 1 <<< (t-lo) else 0

theorem one_tile {lo hi q : ℕ} {v : Tile} (ok : valid lo hi v=true) (l : lo ≤ q) (h : q ≤ hi)
    (hit : (part lo (hi+1-lo) v).testBit (q-lo)=true) : Reach 7 q := by
  obtain ⟨spec,absent⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨num,nz,bound,weight,sub,start,below⟩ := of_decide_eq_true spec
  simp only [part,cap_bit,Nat.testBit_shiftRight,Bool.and_eq_true] at hit
  have eq : lo-v.1+(q-lo)=q-v.1 := by omega
  rw [eq] at hit
  obtain ⟨T,ts,ct,wt⟩ := base_sound (k:=7-v.2.length) (by omega) (by omega : q-v.1 < maxQ) hit.1
  have dis : Disjoint T v.2.toFinset := by
    rw [Finset.disjoint_left]
    intro p pt pf
    have bigger := of_decide_eq_true (List.all_eq_true.mp absent p (List.mem_toFinset.mp pf))
    have least := Finset.single_le_sum (f:=PrimeFourthCover.W) (fun i _ => Nat.zero_le _) pt
    rw [wt] at least; omega
  refine ⟨T∪v.2.toFinset,Finset.union_subset ts (primes_explicit ▸ sub),?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,ct,num];omega
  · rw [Finset.sum_union dis,weight,wt];omega

theorem layer_hit {lo hi q : ℕ} (vs : List Tile) (cert : vs.all (valid lo hi)=true) (l : lo ≤ q) (h : q ≤ hi)
    (hit : (layer lo (hi+1-lo) vs).testBit (q-lo)=true) : Reach 7 q := by
  induction vs with
  | nil => simp [layer] at hit
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
    rcases Bool.or_eq_true_iff.mp (by simpa only [layer,Nat.testBit_or] using hit) with yes|rest
    · exact one_tile head l h yes
    · exact ih tail rest

theorem band {lo hi q : ℕ} (vs : List Tile) (e : Option ℕ) (backup : ∀ t∈e,Reach 7 t)
    (ok : vs.all (valid lo hi)=true) (mask : layer lo (hi+1-lo) vs ||| rescue lo e=(1 <<< (hi+1-lo))-1)
    (l : lo ≤ q) (h : q ≤ hi) : Reach 7 q := by
  have eq := congrArg (fun x : ℕ => x.testBit (q-lo)) mask
  simp only [Nat.testBit_or,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : q-lo < hi+1-lo),Bool.or_eq_true] at eq
  rcases eq with row|other
  · exact layer_hit vs ok l h row
  · cases e with
    | none => simp [rescue] at other
    | some t =>
      by_cases lo_ : lo ≤ t
      · simp only [rescue,if_pos lo_,Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq] at other
        have eq : q=t := by omega
        exact eq ▸ backup t rfl
      · simp [rescue,lo_] at other
end PrimeFourthCover.SlimLower7
namespace PrimeFourthCover.SlimLower7
open PrimeFourthWindows PrimeFourthWide PrimeFourthUniversal.Cross
def chunk : ℕ := 5000000
def mask (n : ℕ) := (1 <<< n)-1
def bankN (step count x : ℕ) := (List.range count).map fun i => (x >>> (step*i)) &&& mask (2*step)
abbrev bank := bankN chunk 34
def fastPart (lo w : ℕ) (v : Tile) :=
  let i:=lo-v.1
  let word:=((bank (baseWord (7-v.2.length)))[i/chunk]?.getD 0)
  (word >>> (i%chunk)) &&& mask w

private theorem extract (x ix w step count : ℕ) (pos : 0 < step) (width : w ≤ step) (ib : ix/step < count) :
    (((bankN step count x)[ix/step]?.getD 0) >>> (ix%step)) &&& mask w=capWord (x >>> ix) w := by
  have atI : ((bankN step count x)[ix/step]?.getD 0)=((x >>> (step*(ix/step))) &&& mask (2*step)) := by
    simp [bankN,List.getElem?_map,List.getElem?_range,ib]
  rw [atI,cap_mask]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  have ident := Nat.mod_add_div ix step
  have less := Nat.mod_lt ix pos
  by_cases wi : i < w
  · have hi : ix%step+i < 2*step := by omega
    have eq : step*(ix/step)+(ix%step+i)=ix+i := by omega
    simp [eq,hi,wi]
  · simp [wi]

theorem part_eq {lo w : ℕ} (v : Tile) (width : w ≤ chunk) (small : lo-v.1 < maxQ) :
    fastPart lo w v=part lo w v :=
  extract (baseWord (7-v.2.length)) (lo-v.1) w chunk 34 (by decide) width (by change (lo-v.1)/5000000 < 34;change lo-v.1 < 170000000 at small;omega)

def layers (lo w : ℕ) : List Tile → ℕ
  | [] => 0
  | v::vs => fastPart lo w v ||| layers lo w vs

theorem layers_eq {lo hi : ℕ} {vs : List Tile} (fit : hi+1-lo ≤ chunk) (nonempty : lo ≤ hi)
    (cert : vs.all (valid lo hi)=true) : layers lo (hi+1-lo) vs=layer lo (hi+1-lo) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp cert
    have spec := of_decide_eq_true (Bool.and_eq_true_iff.mp head).1
    have bound : hi-v.1 < maxQ := spec.2.2.2.2.2.2
    simp only [layers,layer,ih tail,part_eq v fit (by omega : lo-v.1 < maxQ)]

structure Slab where
  first : ℕ
  last : ℕ
  tiles : List Tile
  exception : Option ℕ
def Slab.pass (s : Slab) := decide (layers s.first (s.last+1-s.first) s.tiles ||| rescue s.first s.exception=mask (s.last+1-s.first))

theorem Slab.reach {s : Slab} (width : s.last+1-s.first ≤ chunk) (backup : ∀ t ∈ s.exception, Reach 7 t)
    (legal : s.tiles.all (valid s.first s.last)=true) (ok : s.pass=true) (q : ℕ) (lo : s.first ≤ q) (hi : q ≤ s.last) : Reach 7 q := by
  apply band s.tiles s.exception backup legal _ lo hi
  have eq := of_decide_eq_true ok
  change layers s.first (s.last+1-s.first) s.tiles ||| rescue s.first s.exception=mask (s.last+1-s.first) at eq
  rwa [layers_eq width (lo.trans hi) legal] at eq
end PrimeFourthCover.SlimLower7

namespace PrimeFourthCover.SlimLower7.Checked
open PrimeFourthRows PrimeFourthBand Finset
theorem rescue737657273 : Reach 7 737657273 := by
  refine ⟨([67, 239, 271, 293, 311, 389, 599] : List ℕ).toFinset,?_,?_,?_⟩
  · rw [primes_explicit];decide +kernel
  · decide +kernel
  · decide +kernel
theorem rescue864482594 : Reach 7 864482594 := by
  refine ⟨([37, 353, 373, 397, 409, 479, 509] : List ℕ).toFinset,?_,?_,?_⟩
  · rw [primes_explicit];decide +kernel
  · decide +kernel
  · decide +kernel
end PrimeFourthCover.SlimLower7.Checked

namespace PrimeFourthCover.SlimLower7.Checked
def makeTile (xs : List ℕ) : Tile := ((xs.map PrimeFourthCover.W).sum,xs)
end PrimeFourthCover.SlimLower7.Checked
namespace PrimeFourthCover.SlimLower7.Checked
def slab96 : Slab := ⟨1196306294,1201306293,(([[727],[719],[709],[541,653],[479,683],[593,613],[499,673],[503,673],[593,617],[457,683],[593,607],[491,677],[449,691],[487,677],[563,641],[443,691],[599,607],[599,613],[557,641],[601,617],[587,619],[599,619],[593,619],[601,607],[523,661],[547,647],[491,683],[557,643],[557,653],[563,647],[521,661],[479,673],[557,647],[601,613],[463,691],[523,659],[491,673],[487,673],[571,631],[463,683],[587,617],[479,677],[421,701],[541,659],[563,643],[457,691],[541,647],[563,631],[467,683],[433,691],[503,677],[569,631],[509,673],[443,701],[577,619],[607,613],[467,691],[547,643],[599,617],[439,691],[547,641],[541,643],[409,701],[577,631],[587,613],[461,691],[521,659],[419,701],[487,683],[571,641],[431,691],[461,463,647],[461,683],[523,653],[569,641],[523,673],[431,701],[587,631],[433,701],[401,701],[509,677],[499,683],[463,677],[509,661],[547,659],[577,641],[571,647],[439,701],[443,683],[439,683],[467,677],[599,601],[461,677],[571,643],[521,677],[607,617],[541,661],[577,617],[593,601],[541,641],[499,677],[523,647],[587,607],[593,631],[577,643],[521,653],[547,661],[449,701],[523,677],[491,563,569],[601,619],[503,683],[499,661],[467,673],[479,691],[479,487,631],[397,701],[461,479,643],[457,677],[397,401,691],[571,617],[613,617],[509,659],[577,613],[463,673],[503,661],[509,683],[467,523,613],[557,659],[491,661],[571,619],[593,599],[521,541,571],[503,659],[563,653],[463,541,607],[461,673],[419,691],[449,683],[433,461,653],[569,617],[467,523,619],[521,647],[491,691],[463,557,599],[569,643],[487,691],[463,547,599],[449,677],[461,701],[467,569,593],[443,463,653],[569,619]] : List (List ℕ)).map makeTile),none⟩
def slab97 : Slab := ⟨1201306294,1206306293,(([[719],[727],[709],[571,631],[557,641],[593,619],[523,673],[499,677],[449,691],[599,613],[593,617],[541,653],[523,659],[499,673],[557,647],[569,641],[593,613],[557,643],[569,631],[541,647],[563,643],[577,631],[457,691],[601,613],[509,673],[599,607],[433,701],[467,683],[523,661],[599,619],[487,677],[521,661],[443,691],[487,683],[503,673],[461,683],[547,653],[491,683],[563,647],[491,677],[421,701],[601,617],[461,691],[503,677],[479,677],[599,617],[491,673],[587,619],[541,661],[419,701],[521,659],[569,643],[479,691],[563,641],[467,677],[467,691],[541,659],[509,677],[439,691],[563,631],[547,659],[443,701],[571,643],[463,683],[487,673],[547,647],[587,617],[521,673],[523,653],[503,683],[431,701],[479,673],[479,683],[571,647],[557,653],[607,613],[569,647],[439,701],[601,619],[587,613],[499,523,601],[499,683],[563,653],[449,683],[457,673],[463,691],[433,691],[509,659],[607,617],[601,607],[547,643],[577,641],[461,677],[593,607],[509,661],[587,631],[509,653],[599,601],[503,661],[541,643],[577,619],[409,701],[449,677],[457,701],[463,677],[449,701],[577,647],[613,619],[547,641],[547,661],[431,691],[541,641],[419,691],[463,701],[557,659],[593,599],[593,631],[521,653],[523,677],[457,683],[571,617],[569,619],[487,691],[467,673],[607,619],[461,467,653],[577,617],[431,569,613],[571,619],[503,659],[599,631],[509,683],[467,563,587],[613,617],[463,673],[569,653],[523,647],[443,541,619],[569,617],[439,683],[461,499,631],[443,683],[491,563,577],[587,601],[499,659],[521,647],[521,677],[431,547,617],[419,587,599],[557,661],[461,673],[461,569,587],[491,569,571],[431,487,653],[503,509,617],[487,499,619],[509,563,569]] : List (List ℕ)).map makeTile),none⟩
def slab98 : Slab := ⟨1206306294,1211306293,(([[719],[709],[727],[479,683],[733],[577,631],[569,641],[563,641],[547,653],[593,619],[607,613],[491,677],[467,683],[541,661],[593,617],[599,613],[541,653],[557,647],[557,643],[503,677],[457,691],[541,659],[503,673],[601,617],[509,673],[499,677],[563,643],[461,691],[499,673],[433,701],[601,613],[577,619],[449,691],[571,631],[443,691],[587,619],[421,701],[487,683],[599,619],[599,607],[569,643],[601,619],[547,647],[443,701],[461,683],[557,641],[557,653],[571,643],[467,691],[463,683],[491,683],[587,631],[479,677],[569,631],[479,691],[547,661],[587,617],[431,701],[521,673],[491,673],[599,617],[547,659],[563,647],[523,673],[523,659],[457,683],[523,653],[509,661],[587,607],[563,631],[503,683],[577,643],[521,659],[487,691],[593,607],[593,613],[521,677],[463,691],[409,701],[593,599],[439,701],[563,653],[487,673],[587,613],[569,647],[463,677],[461,701],[439,691],[541,647],[599,601],[461,677],[479,673],[521,661],[487,677],[523,677],[607,619],[467,677],[449,683],[433,691],[569,653],[607,617],[449,701],[503,563,569],[523,661],[509,521,601],[599,631],[499,503,617],[541,643],[557,631],[577,617],[431,691],[523,647],[443,683],[499,683],[397,433,683],[547,643],[571,641],[419,701],[491,691],[521,541,577],[547,641],[503,661],[449,457,659],[431,467,661],[509,677],[577,647],[457,461,653],[521,557,571],[571,653],[557,661],[571,619],[593,601],[601,607],[487,521,607],[463,673],[557,659],[593,631],[509,557,569],[463,701],[601,631],[499,659],[457,677]] : List (List ℕ)).map makeTile),none⟩
def slab99 : Slab := ⟨1211306294,1216306293,(([[719],[733],[727],[499,673],[709],[557,647],[563,647],[509,677],[563,641],[601,613],[461,691],[523,661],[541,659],[577,631],[599,613],[467,683],[569,641],[563,643],[491,683],[569,643],[487,677],[449,691],[509,673],[463,691],[487,683],[457,691],[541,661],[593,617],[433,701],[503,673],[479,683],[557,653],[601,607],[571,643],[593,619],[523,659],[491,677],[431,701],[541,653],[499,677],[547,653],[439,691],[503,677],[467,691],[571,641],[593,613],[523,673],[569,631],[521,659],[439,701],[491,673],[541,647],[463,683],[599,619],[563,653],[557,641],[587,619],[547,659],[587,631],[557,643],[521,661],[599,617],[569,647],[487,691],[547,647],[601,617],[599,607],[613,617],[587,617],[487,673],[607,617],[461,683],[577,619],[587,613],[421,701],[443,701],[479,677],[607,613],[521,673],[479,691],[557,659],[457,683],[547,641],[433,691],[571,631],[431,691],[571,619],[577,643],[499,683],[443,691],[569,653],[509,661],[577,641],[409,701],[599,601],[563,631],[601,619],[443,547,617],[557,631],[419,701],[463,677],[571,647],[577,647],[587,641],[467,677],[541,643],[593,607],[547,643],[523,677],[577,613],[569,619],[503,683],[461,701],[523,653],[449,701],[449,683],[521,653],[419,557,619],[457,569,593],[541,641],[557,661],[593,631],[443,467,661],[463,491,641],[509,683],[431,569,607],[607,619],[601,631],[499,523,601],[503,661],[491,691],[461,499,641],[509,659],[457,491,641],[457,701],[577,617],[599,631],[499,661],[457,677],[443,557,613],[563,659],[587,607],[431,563,613],[461,487,643]] : List (List ℕ)).map makeTile),none⟩
def pack96 := [slab96,slab97,slab98,slab99]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 35000000 in
private theorem checked96 : pack96.all Slab.pass=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers96 (q : ℕ) (lo : 1196306294≤q) (hi : q≤1201306293) : Reach 7 q :=
  Slab.reach (s:=slab96) (by decide) (by simp [slab96]) (by decide +kernel) (List.all_eq_true.mp checked96 slab96 (by simp [pack96])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers97 (q : ℕ) (lo : 1201306294≤q) (hi : q≤1206306293) : Reach 7 q :=
  Slab.reach (s:=slab97) (by decide) (by simp [slab97]) (by decide +kernel) (List.all_eq_true.mp checked96 slab97 (by simp [pack96])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers98 (q : ℕ) (lo : 1206306294≤q) (hi : q≤1211306293) : Reach 7 q :=
  Slab.reach (s:=slab98) (by decide) (by simp [slab98]) (by decide +kernel) (List.all_eq_true.mp checked96 slab98 (by simp [pack96])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers99 (q : ℕ) (lo : 1211306294≤q) (hi : q≤1216306293) : Reach 7 q :=
  Slab.reach (s:=slab99) (by decide) (by simp [slab99]) (by decide +kernel) (List.all_eq_true.mp checked96 slab99 (by simp [pack96])) q lo hi
end PrimeFourthCover.SlimLower7.Checked
namespace PrimeFourthCover.SlimLower7.Checked
def slab100 : Slab := ⟨1216306294,1221306293,(([[709],[727],[719],[593,619],[521,673],[433,701],[733],[577,631],[599,613],[557,647],[601,613],[449,691],[509,673],[607,613],[461,691],[563,641],[599,617],[487,677],[499,677],[499,673],[547,659],[467,691],[449,701],[547,653],[599,619],[541,661],[503,683],[431,701],[601,617],[479,683],[479,691],[577,641],[577,619],[593,617],[577,643],[571,647],[439,701],[419,701],[599,607],[587,631],[571,641],[463,691],[491,677],[421,701],[569,641],[547,661],[557,641],[601,619],[563,647],[523,673],[457,691],[467,683],[541,659],[563,643],[607,617],[503,677],[601,607],[541,653],[431,691],[443,701],[523,677],[503,673],[571,631],[523,659],[593,613],[443,691],[523,661],[491,683],[563,653],[587,619],[569,631],[547,647],[607,619],[409,701],[503,661],[587,617],[569,647],[547,641],[463,683],[521,659],[569,643],[439,691],[457,683],[593,631],[521,661],[491,673],[577,647],[613,617],[557,653],[557,643],[479,677],[467,563,593],[521,677],[599,601],[509,683],[487,691],[461,677],[587,613],[601,631],[557,659],[467,701],[509,661],[457,701],[547,643],[617,619],[461,701],[449,683],[571,653],[523,653],[463,701],[479,673],[461,683],[467,673],[457,461,653],[521,683],[571,619],[593,607],[433,691],[563,631],[463,677],[499,683],[509,659],[509,677],[463,571,601],[491,691],[563,661],[503,659],[541,643],[499,691],[569,653],[593,601],[587,641],[593,599],[401,701],[557,631],[457,487,647],[439,541,617],[499,661],[571,643],[443,683],[457,467,653]] : List (List ℕ)).map makeTile),none⟩
def slab101 : Slab := ⟨1221306294,1226306293,(([[727],[719],[733],[461,691],[563,643],[593,619],[563,647],[457,691],[433,701],[577,631],[569,643],[491,677],[599,619],[503,677],[541,661],[571,641],[607,617],[463,691],[599,617],[601,613],[491,683],[569,641],[601,617],[509,677],[593,617],[499,677],[547,653],[557,643],[499,683],[503,673],[571,643],[439,709],[601,619],[577,643],[541,653],[487,683],[547,661],[479,683],[557,647],[431,701],[569,647],[439,701],[601,607],[599,613],[509,673],[557,641],[587,631],[521,673],[419,709],[421,709],[449,691],[419,701],[467,683],[479,691],[443,701],[557,653],[607,613],[523,659],[461,677],[547,647],[563,641],[607,619],[461,683],[593,613],[547,659],[467,691],[541,659],[523,661],[613,619],[577,641],[523,673],[557,659],[521,661],[439,691],[593,607],[421,701],[577,647],[409,709],[563,653],[463,701],[587,617],[491,691],[431,709],[587,613],[593,631],[491,673],[599,607],[499,673],[487,691],[587,619],[457,701],[389,709],[563,659],[577,619],[523,683],[523,677],[487,677],[433,709],[449,701],[571,631],[571,647],[613,617],[569,631],[401,709],[521,653],[569,653],[509,683],[499,691],[547,641],[479,677],[547,643],[541,647],[541,641],[557,661],[443,691],[463,683],[467,701],[503,563,569],[541,673],[443,683],[587,641],[521,659],[503,683],[587,607],[431,691],[461,701],[599,601],[439,587,601],[563,661],[449,683],[509,659],[467,677],[487,673],[571,653],[587,643],[397,709],[563,631],[457,487,643],[521,677],[431,563,613],[433,691],[409,701],[487,521,613],[433,571,607],[593,641],[577,653],[503,691],[457,491,643],[443,709],[487,547,601],[463,677],[509,661],[523,653]] : List (List ℕ)).map makeTile),none⟩
def slab102 : Slab := ⟨1226306294,1231306293,(([[719],[727],[733],[503,677],[563,647],[599,619],[463,691],[491,683],[443,701],[599,617],[499,677],[433,701],[487,683],[563,653],[601,607],[541,653],[571,641],[509,677],[467,691],[557,647],[577,641],[509,673],[457,691],[461,691],[461,701],[541,661],[563,643],[601,613],[599,607],[431,701],[547,653],[541,659],[569,643],[607,617],[601,617],[601,619],[521,677],[467,683],[557,661],[557,653],[587,631],[569,647],[547,659],[521,673],[479,691],[499,683],[563,641],[607,613],[449,691],[479,683],[593,631],[571,643],[557,643],[463,683],[593,619],[421,709],[587,613],[523,673],[599,613],[557,641],[503,673],[557,659],[487,691],[463,701],[487,677],[523,677],[523,659],[547,661],[431,709],[491,691],[613,619],[569,653],[569,641],[593,617],[439,701],[593,613],[577,631],[419,709],[571,647],[487,673],[577,643],[571,631],[607,619],[499,673],[613,617],[523,661],[577,647],[439,691],[521,661],[547,647],[509,683],[457,701],[503,683],[401,709],[479,677],[449,701],[433,691],[569,631],[389,709],[421,701],[491,673],[491,677],[587,641],[433,709],[443,691],[541,643],[587,619],[587,617],[601,631],[563,661],[443,709],[461,683],[449,541,619],[521,659],[383,709],[577,653],[397,709],[439,709],[499,691],[463,677],[563,631],[593,607],[523,683],[523,653],[431,691],[599,601],[547,641],[541,647],[463,557,601],[571,653],[461,499,643],[449,479,653],[467,677],[521,653],[587,643],[479,523,617],[509,659],[461,521,631],[521,683],[457,571,593],[461,677],[457,683],[449,683],[419,701],[563,659],[409,701],[479,701],[449,457,661],[463,541,617],[503,569,571],[509,661],[503,691],[449,709],[547,643],[577,617]] : List (List ℕ)).map makeTile),none⟩
def slab103 : Slab := ⟨1231306294,1236306293,(([[719],[727],[733],[563,653],[449,701],[421,709],[587,631],[503,673],[607,613],[569,641],[461,691],[523,673],[487,691],[601,617],[541,661],[599,613],[577,641],[569,643],[571,641],[599,619],[479,691],[457,691],[557,643],[577,643],[509,677],[431,701],[463,691],[499,677],[601,619],[593,617],[443,701],[593,619],[461,701],[571,643],[547,659],[563,643],[563,647],[569,631],[467,691],[547,661],[449,691],[601,613],[569,647],[521,673],[487,683],[491,683],[547,653],[607,617],[509,673],[557,647],[433,701],[563,659],[463,701],[593,631],[409,709],[503,683],[499,673],[587,619],[419,709],[557,661],[463,683],[523,661],[521,677],[587,617],[491,677],[599,601],[557,653],[577,647],[457,701],[541,659],[491,673],[571,647],[479,683],[503,677],[439,701],[607,619],[577,631],[491,691],[599,617],[557,641],[601,631],[509,683],[547,647],[431,709],[421,701],[587,643],[563,641],[523,659],[523,677],[401,709],[577,653],[613,619],[569,653],[487,677],[439,709],[443,691],[523,653],[541,673],[499,683],[557,659],[521,659],[587,641],[547,643],[571,631],[601,607],[571,653],[409,701],[541,643],[503,691],[563,631],[461,683],[571,659],[419,701],[487,673],[389,709],[563,661],[443,709],[599,607],[443,509,647],[613,617],[499,691],[457,487,647],[521,661],[433,709],[421,499,661],[467,701],[509,691],[463,677],[547,641],[449,563,593],[599,631],[397,709],[587,647],[479,547,607],[521,563,571],[541,647],[463,467,653],[461,563,601],[449,683],[587,613],[479,701],[607,631],[479,677],[479,557,599],[523,683],[463,547,607],[449,467,659],[443,571,599],[541,653],[479,569,587],[593,641],[449,709]] : List (List ℕ)).map makeTile),none⟩
def pack100 := [slab100,slab101,slab102,slab103]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 35000000 in
private theorem checked100 : pack100.all Slab.pass=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers100 (q : ℕ) (lo : 1216306294≤q) (hi : q≤1221306293) : Reach 7 q :=
  Slab.reach (s:=slab100) (by decide) (by simp [slab100]) (by decide +kernel) (List.all_eq_true.mp checked100 slab100 (by simp [pack100])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers101 (q : ℕ) (lo : 1221306294≤q) (hi : q≤1226306293) : Reach 7 q :=
  Slab.reach (s:=slab101) (by decide) (by simp [slab101]) (by decide +kernel) (List.all_eq_true.mp checked100 slab101 (by simp [pack100])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers102 (q : ℕ) (lo : 1226306294≤q) (hi : q≤1231306293) : Reach 7 q :=
  Slab.reach (s:=slab102) (by decide) (by simp [slab102]) (by decide +kernel) (List.all_eq_true.mp checked100 slab102 (by simp [pack100])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers103 (q : ℕ) (lo : 1231306294≤q) (hi : q≤1236306293) : Reach 7 q :=
  Slab.reach (s:=slab103) (by decide) (by simp [slab103]) (by decide +kernel) (List.all_eq_true.mp checked100 slab103 (by simp [pack100])) q lo hi
end PrimeFourthCover.SlimLower7.Checked
namespace PrimeFourthCover.SlimLower7.Checked
def slab104 : Slab := ⟨1236306294,1241306293,(([[727],[587,631],[719],[733],[547,659],[491,683],[443,701],[577,641],[601,617],[457,691],[499,683],[569,643],[563,647],[607,613],[541,661],[449,701],[601,619],[599,619],[593,631],[607,617],[479,683],[433,701],[563,641],[523,673],[421,709],[571,641],[547,661],[521,673],[509,677],[569,647],[457,701],[571,643],[599,617],[509,673],[593,619],[521,677],[569,641],[439,701],[479,691],[599,613],[571,647],[463,701],[509,683],[601,613],[431,709],[557,653],[499,673],[487,691],[431,701],[463,691],[467,691],[499,677],[491,677],[487,683],[487,677],[409,709],[613,619],[503,673],[563,653],[587,643],[491,691],[599,631],[503,691],[523,677],[503,677],[541,659],[577,647],[569,653],[577,643],[547,653],[563,661],[563,643],[587,641],[449,691],[601,631],[449,709],[467,701],[593,617],[557,659],[421,701],[587,619],[571,653],[521,661],[397,709],[541,673],[557,647],[439,709],[457,523,631],[557,643],[541,653],[613,617],[401,709],[461,701],[457,569,601],[503,683],[547,647],[419,701],[569,631],[571,631],[461,691],[607,619],[457,683],[547,673],[461,683],[433,709],[599,607],[541,677],[557,661],[607,631],[467,487,647],[523,661],[521,659],[419,709],[463,683],[587,613],[601,607],[457,547,619],[593,641],[547,643],[587,617],[457,709],[491,673],[577,653],[569,659],[479,557,601],[587,647],[389,709],[557,641],[503,547,593],[509,691],[449,683],[541,547,569],[569,661],[443,709],[479,673],[577,631],[509,563,571],[443,691],[479,701],[541,647],[593,607],[439,691],[433,691],[457,461,659],[521,683],[479,677],[467,571,593],[449,463,659],[577,619],[431,487,659],[523,659],[421,491,661],[499,571,577],[563,631],[617,619],[523,683],[449,571,601],[467,547,617],[457,479,653],[463,467,653],[547,641],[491,499,631],[487,557,607],[449,577,613],[593,643],[509,661],[599,601],[449,457,661],[487,673]] : List (List ℕ)).map makeTile),none⟩
def slab105 : Slab := ⟨1241306294,1246306293,(([[733],[719],[587,631],[607,613],[499,683],[571,643],[523,673],[727],[443,701],[571,647],[521,677],[569,643],[509,677],[487,683],[577,641],[521,673],[571,641],[599,619],[541,661],[593,641],[491,683],[547,661],[599,617],[467,691],[503,683],[607,617],[593,631],[541,659],[439,701],[499,677],[593,613],[479,691],[547,659],[563,653],[601,617],[601,619],[607,619],[577,643],[449,701],[431,709],[557,659],[577,647],[463,691],[503,673],[577,631],[479,683],[523,677],[421,709],[457,691],[593,619],[587,643],[419,709],[467,701],[601,613],[433,701],[557,643],[571,653],[569,653],[487,691],[433,709],[569,641],[557,653],[491,691],[431,701],[563,661],[509,673],[563,641],[557,661],[569,647],[613,617],[523,683],[461,701],[563,647],[461,683],[599,631],[547,653],[557,647],[521,683],[461,691],[443,709],[587,641],[431,487,653],[409,709],[601,607],[439,709],[523,661],[503,691],[503,677],[607,631],[613,619],[509,683],[457,701],[587,619],[523,659],[449,691],[587,617],[593,607],[509,691],[479,701],[449,709],[463,701],[547,643],[577,653],[457,683],[499,691],[557,641],[457,461,661],[491,677],[467,569,599],[521,659],[487,523,617],[563,643],[599,601],[461,709],[467,683],[601,631],[401,709],[457,709],[499,521,619],[479,677],[421,701],[599,607],[541,647],[509,521,613],[587,647],[419,701],[547,641],[541,673],[457,467,661],[569,661],[463,683],[457,541,617],[487,563,593],[593,617],[499,673],[599,613],[443,691],[563,631],[541,677],[487,499,631],[443,557,617],[397,709],[521,563,571],[571,631],[571,661],[449,479,647],[569,659],[487,673],[487,677],[491,541,599],[439,691],[569,631],[431,457,673],[449,467,659],[499,571,577],[491,673],[421,577,613]] : List (List ℕ)).map makeTile),none⟩
def slab106 : Slab := ⟨1246306294,1251306293,(([[727],[733],[719],[739],[577,641],[547,659],[479,691],[569,647],[607,617],[521,677],[587,631],[521,673],[443,701],[449,701],[523,673],[601,619],[593,631],[557,653],[577,643],[547,661],[607,613],[563,653],[503,683],[499,683],[571,643],[491,691],[599,613],[421,709],[601,617],[571,641],[509,677],[569,643],[541,661],[433,709],[487,691],[587,641],[571,647],[487,677],[439,701],[569,641],[491,683],[487,683],[577,647],[499,677],[557,647],[557,659],[499,691],[461,691],[523,677],[599,619],[563,643],[461,701],[439,709],[521,683],[607,619],[599,617],[563,647],[509,673],[601,613],[541,659],[463,701],[563,641],[457,701],[479,683],[487,701],[467,691],[509,683],[457,691],[587,643],[443,691],[613,617],[571,653],[557,661],[593,643],[601,631],[433,701],[599,631],[547,653],[593,619],[541,653],[409,709],[577,653],[419,701],[577,631],[463,691],[419,709],[569,653],[503,673],[523,683],[487,673],[593,647],[593,617],[491,677],[613,619],[449,691],[563,661],[593,641],[431,701],[467,701],[521,661],[571,631],[557,643],[547,673],[587,647],[601,607],[467,683],[541,677],[479,701],[439,491,661],[431,709],[587,617],[547,647],[463,683],[461,683],[563,659],[599,641],[599,607],[607,631],[499,673],[421,701],[503,677],[509,691],[587,619],[433,503,661],[569,659],[433,491,653],[557,641],[503,521,607],[617,619],[439,541,631],[449,709],[491,569,593],[431,577,607],[397,709],[443,709],[503,691],[523,659],[547,643],[463,569,601],[457,461,661],[491,673],[463,547,613],[457,709],[499,571,577],[457,479,653],[593,613],[523,661],[569,631],[449,491,647],[409,467,677],[439,691],[463,709],[443,577,613],[461,571,593]] : List (List ℕ)).map makeTile),none⟩
def slab107 : Slab := ⟨1251306294,1256306293,(([[727],[719],[733],[479,691],[571,643],[739],[523,673],[607,617],[449,701],[547,661],[503,683],[521,673],[593,631],[577,643],[563,647],[601,617],[587,631],[563,653],[571,647],[569,647],[431,709],[499,683],[443,701],[607,619],[521,677],[577,641],[557,659],[509,677],[491,691],[461,701],[571,641],[557,653],[599,619],[563,661],[467,691],[467,701],[599,631],[557,661],[613,617],[547,659],[487,683],[509,683],[419,709],[587,641],[463,691],[421,709],[457,701],[569,643],[487,691],[569,653],[601,619],[503,677],[491,677],[463,701],[433,709],[599,617],[587,643],[569,661],[541,661],[571,659],[593,619],[409,709],[541,673],[503,673],[509,673],[541,659],[491,683],[571,653],[563,643],[439,701],[439,709],[523,677],[557,647],[601,631],[571,631],[499,677],[521,661],[521,683],[563,659],[487,677],[541,677],[457,691],[547,653],[601,613],[523,683],[569,659],[613,619],[479,683],[593,617],[569,631],[503,691],[607,613],[461,691],[431,701],[499,691],[577,653],[569,641],[587,647],[577,631],[547,677],[563,641],[449,709],[607,631],[463,683],[421,701],[593,641],[479,701],[523,661],[523,659],[593,643],[491,569,587],[557,641],[449,691],[457,709],[577,647],[601,641],[401,709],[541,653],[509,691],[457,683],[499,673],[443,691],[599,613],[593,613],[443,709],[439,691],[491,673],[587,619],[467,499,647],[433,701],[419,701],[571,661],[487,673],[479,557,601],[577,659],[521,569,577],[547,647],[599,643],[461,709],[613,631],[397,709],[521,563,571],[461,491,643],[463,503,643]] : List (List ℕ)).map makeTile),none⟩
def pack104 := [slab104,slab105,slab106,slab107]
set_option maxRecDepth 45000 in
set_option maxHeartbeats 35000000 in
private theorem checked104 : pack104.all Slab.pass=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers104 (q : ℕ) (lo : 1236306294≤q) (hi : q≤1241306293) : Reach 7 q :=
  Slab.reach (s:=slab104) (by decide) (by simp [slab104]) (by decide +kernel) (List.all_eq_true.mp checked104 slab104 (by simp [pack104])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers105 (q : ℕ) (lo : 1241306294≤q) (hi : q≤1246306293) : Reach 7 q :=
  Slab.reach (s:=slab105) (by decide) (by simp [slab105]) (by decide +kernel) (List.all_eq_true.mp checked104 slab105 (by simp [pack104])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers106 (q : ℕ) (lo : 1246306294≤q) (hi : q≤1251306293) : Reach 7 q :=
  Slab.reach (s:=slab106) (by decide) (by simp [slab106]) (by decide +kernel) (List.all_eq_true.mp checked104 slab106 (by simp [pack104])) q lo hi
set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem covers107 (q : ℕ) (lo : 1251306294≤q) (hi : q≤1256306293) : Reach 7 q :=
  Slab.reach (s:=slab107) (by decide) (by simp [slab107]) (by decide +kernel) (List.all_eq_true.mp checked104 slab107 (by simp [pack104])) q lo hi
end PrimeFourthCover.SlimLower7.Checked
namespace PrimeFourthCover.SlimLower7.Checked
open PrimeFourthUniversal
theorem piece4x1 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.H1 := by
  intro q lo hi
  have goal : Reach 7 q := by
    by_cases h96 : q≤1201306293
    · exact covers96 q (by omega) h96
    by_cases h97 : q≤1206306293
    · exact covers97 q (by omega) h97
    by_cases h98 : q≤1211306293
    · exact covers98 q (by omega) h98
    by_cases h99 : q≤1216306293
    · exact covers99 q (by omega) h99
    by_cases h100 : q≤1221306293
    · exact covers100 q (by omega) h100
    by_cases h101 : q≤1226306293
    · exact covers101 q (by omega) h101
    by_cases h102 : q≤1231306293
    · exact covers102 q (by omega) h102
    by_cases h103 : q≤1236306293
    · exact covers103 q (by omega) h103
    by_cases h104 : q≤1241306293
    · exact covers104 q (by omega) h104
    by_cases h105 : q≤1246306293
    · exact covers105 q (by omega) h105
    by_cases h106 : q≤1251306293
    · exact covers106 q (by omega) h106
    exact covers107 q (by omega) hi
  exact from_reach (k:=7) (h:=0) (by decide : 88<240) (by omega) (by decide +kernel) (by omega) (by simpa using goal)
end PrimeFourthCover.SlimLower7.Checked
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1.H1 := PrimeFourthCover.SlimLower7.Checked.piece4x1
