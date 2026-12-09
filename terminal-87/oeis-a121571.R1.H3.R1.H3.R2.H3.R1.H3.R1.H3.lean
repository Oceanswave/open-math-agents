import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1
import Mathlib

/-! Certify a congruence class of quotient sums using prime subset sums and a sparse bitset recurrence. Credit: @Oceanswave. -/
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
def W (p : ℕ) := p^4/240
end PrimeFourthCover

namespace PrimeFourthCover
open Finset PrimeFourthRows PrimeFourthBand

def Reach (k q : ℕ) : Prop := ∃ T ⊆ primes.toFinset, T.card=k ∧ ∑ p ∈ T, W p=q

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

end PrimeFourthUniversal.Cross

namespace PrimeFourthUniversal.Cross.Top
open PrimeFourthWindows
def inject (off w d x : ℕ) :=
  if off ≤ d then move w (d-off) x else capWord (x >>> (off-d)) w

private theorem inject_bit (off w d x i : ℕ) (lo : i < w) :
    (inject off w d x).testBit i=(decide (d ≤ off+i) && x.testBit (off+i-d)) := by
  by_cases up : off ≤ d
  · rw [inject,if_pos up,move_bit _ _ _ _ lo,show i-(d-off)=off+i-d by omega]
    simp only [show d-off ≤ i ↔ d ≤ off+i by omega]
  · simp [inject,up,cap_bit,lo,Nat.testBit_shiftRight,show d ≤ off+i by omega,show off-d+i=off+i-d by omega]
end PrimeFourthUniversal.Cross.Top

namespace PrimeFourthCover.Moving
abbrev Word := ℕ×ℕ
def Mem (v : Word) (q : ℕ) := v.1 ≤ q ∧ q < v.1+v.2
def inside (a b : Word) := decide (a.2=0 ∨ (b.1≤a.1 ∧ a.1+a.2≤b.1+b.2))
def meet (a b : Word) : Word := (max a.1 b.1,min (a.1+a.2) (b.1+b.2)-max a.1 b.1)
def translated (d : ℕ) (a : Word) : Word := (a.1+d,a.2)
def link (d : ℕ) (oldSpace oldWin newSpace newWin : Word) :=
  inside (translated d oldSpace) newSpace &&
  inside (meet (translated d oldSpace) newWin) (translated d oldWin)

private theorem inside_sound {a b : Word} (h : inside a b=true) {q : ℕ} (v : Mem a q) : Mem b q := by
  have test := of_decide_eq_true h
  unfold Mem at *
  omega
private theorem link_sound {d q : ℕ} {a w b v : Word} (h : link d a w b v=true)
    (src : Mem a q) : Mem b (q+d) ∧ (Mem v (q+d) → Mem w q) := by
  obtain ⟨whole,win⟩ := Bool.and_eq_true_iff.mp h
  have in_ : Mem (translated d a) (q+d) := by simp only [Mem,translated] at *;omega
  refine ⟨inside_sound whole in_,fun dst => ?_⟩
  have middle : Mem (meet (translated d a) v) (q+d) := by simp only [Mem,meet,translated] at *;omega
  have pre := inside_sound win middle
  simp only [Mem,translated] at *;omega
end PrimeFourthCover.Moving

namespace PrimeFourthUniversal.Cross.Project
def width (M c r : ℕ) := (c+(M-1)-r)/M
def previous (M d r : ℕ) := (r+M-d%M)%M
def shift (M d r : ℕ) := (d+previous M d r)/M
private theorem split {M d r : ℕ} (pos : 0<M) (rlt : r<M) :
    previous M d r<M ∧ d+previous M d r=M*shift M d r+r := by
  have h:=Nat.mod_lt d pos
  have id:=Nat.mod_add_div d M
  by_cases le : d%M≤r
  · have pre : previous M d r=r-d%M := by
      unfold previous
      rw [show r+M-d%M=(r-d%M)+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have sum : d+previous M d r=r+M*(d/M) := by omega
    have sh : shift M d r=d/M := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩
  · have pre : previous M d r=r+M-d%M := Nat.mod_eq_of_lt (by omega)
    have sum : d+previous M d r=r+M*(d/M+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    have sh : shift M d r=d/M+1 := by simp [shift,sum,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt rlt]
    exact ⟨by omega,by rw [sum,sh,Nat.add_comm]⟩

theorem width_iff {M c r i : ℕ} (pos : 0<M) (rlt : r<M) : i < width M c r ↔ M*i+r<c := by
  change i < (c+(M-1)-r)/M ↔ _
  rw [show i < (c+(M-1)-r)/M ↔ i+1 ≤ (c+(M-1)-r)/M by omega,Nat.le_div_iff_mul_le pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm i M]
  omega
end PrimeFourthUniversal.Cross.Project

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthWindows PrimeFourthCover.Moving
abbrev Box := ℕ×ℕ
abbrev Layer := List Box
abbrev Edge := ℕ×ℕ×ℕ
abbrev Circuit := List Edge
def select (v : Layer) (j : ℕ) : Box := v[j]?.getD (0,0)
def val (xs : List ℕ) (j : ℕ) := xs[j]?.getD 0
def test (b : Box) (q : ℕ) := decide (b.1≤q ∧ q<b.1+b.2)
def pull (b : Box) (x q : ℕ) := decide (b.1≤q) && x.testBit (q-b.1)
def Enc (state : List ℕ) (raw : ℕ→ℕ→Bool) (space win : Layer) :=
  ∀ j q,(raw j q=true → Mem (select space j) q) ∧
    pull (select win j) (val state j) q=(test (select win j) q && raw j q)
def gate (parent : ℕ→ℕ→Bool) (e : Edge) (q : ℕ) :=
  parent e.1 q || (decide (e.2.2≤q) && parent e.2.1 (q-e.2.2))
def rawNext (cs : Circuit) (parent : ℕ→ℕ→Bool) (j q : ℕ) :=
  (cs[j]?.map (fun e=>gate parent e q)).getD false
def read (target old : Box) (d x : ℕ) := Top.inject target.1 target.2 (old.1+d) x
private theorem source {a b w v : Box} {d q x : ℕ} {f : ℕ→Bool}
    (agree : ∀ i,(f i=true → Mem a i) ∧ pull w x i=(test w i && f i))
    (valid : link d a w b v=true) (inside : Mem v q) :
    (read v w d x).testBit (q-v.1)=(decide (d≤q) && f (q-d)) := by
  have bounds : v.1≤q ∧ q<v.1+v.2 := inside
  rw [read,PrimeFourthUniversal.Cross.Top.inject_bit _ _ _ _ _ (by omega),Nat.add_sub_of_le bounds.1]
  by_cases available : d≤q
  · have id : q-d+d=q := Nat.sub_add_cancel available
    have eq : (decide (w.1+d≤q) && x.testBit (q-(w.1+d)))=pull w x (q-d) := by
      simp only [pull,show w.1≤q-d ↔ w.1+d≤q by omega,show q-(w.1+d)=q-d-w.1 by omega]
    rw [eq,(agree _).2,decide_eq_true available,Bool.true_and]
    cases h : f (q-d)
    · simp
    · have hit:=((PrimeFourthCover.Moving.link_sound valid ((agree _).1 h)).2 (by rw [id];exact inside))
      simp [test,show w.1≤q-d ∧ q-d<w.1+w.2 from hit]
  · simp [available,show ¬w.1+d≤q by omega]

def hull (a b : Box) : Box :=
  if a.2=0 then b else if b.2=0 then a else (min a.1 b.1,max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
def backShift (d : ℕ) (w : Box) : Box := (w.1-d,w.1+w.2-d-(w.1-d))
def circuit (K M d : ℕ) : Circuit :=
  let size:=(K+1)*M
  (List.range size).map fun x =>
    (x,if x/M=0 then size else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
def root : Layer := [(0,1)]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthChunks PrimeFourthCover.Moving
def model (K M : ℕ) (ds : List ℕ) (j q : ℕ) :=
  if j<(K+1)*M then (whole ds (j/M)).testBit (M*q+j%M) else false

private theorem shift_bit {M d r : ℕ} (mp : 0<M) (rp : r<M) (y i : ℕ) :
    (y <<< d).testBit (M*i+r)=
      (decide (Project.shift M d r ≤ i) && y.testBit (M*(i-Project.shift M d r)+Project.previous M d r)) := by
  obtain ⟨lt_,eq⟩:=PrimeFourthUniversal.Cross.Project.split (d:=d) mp rp
  rw [Nat.testBit_shiftLeft]
  by_cases fits : Project.shift M d r ≤ i
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le fits
    have mul : M*i=M*Project.shift M d r+M*z := by rw [hz,Nat.mul_add]
    simp [fits,show d≤M*i+r by omega,show i-Project.shift M d r=z by omega,show M*i+r-d=M*z+Project.previous M d r by omega]
  · have lower : i+1 ≤ Project.shift M d r := by omega
    have mul:=Nat.mul_le_mul_left M lower
    rw [Nat.mul_add,Nat.mul_one] at mul
    simp [fits,show ¬d≤M*i+r by omega]

theorem circuit_model (K M d : ℕ) (mp : 0<M) (ds : List ℕ) :
    rawNext (circuit K M d) (model K M ds)=model K M (d::ds) := by
  funext x i
  let n:=(K+1)*M
  by_cases in_ : x<n
  · have valid : x<(K+1)*M := in_
    have hr : x%M<M := Nat.mod_lt _ mp
    let j:=x/M
    let r:=x%M
    have jl : j<K+1 := (Nat.div_lt_iff_lt_mul mp).mpr in_
    have pre:= (PrimeFourthUniversal.Cross.Project.split (d:=d) mp hr).1
    change Project.previous M d r<M at pre
    have at_ : (circuit K M d)[x]?=some (x,if j=0 then n else (j-1)*M+Project.previous M d r,Project.shift M d r) := by
      simp [circuit,List.getElem?_range,in_,n,j,r] at *
    simp only [rawNext,at_,Option.map_some,Option.getD_some,gate]
    change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds _ (i-Project.shift M d r)))=_
    by_cases z : j=0
    · simp only [if_pos z,model,if_pos valid,show ¬n<(K+1)*M by exact Nat.lt_irrefl _,if_false,Bool.and_false,Bool.or_false]
      change (whole ds j).testBit (M*i+r)=(whole (d::ds) j).testBit (M*i+r)
      rw [z];rfl
    · let u:=(j-1)*M+Project.previous M d r
      have ch : u<n := by
        change (j-1)*M+Project.previous M d r<(K+1)*M
        have ord:=Nat.mul_le_mul_right M (show j≤K+1 by omega)
        have id : (j-1)*M+M=j*M := by rw [←Nat.succ_mul,show (j-1).succ=j from Nat.sub_add_cancel (Nat.pos_of_ne_zero z)]
        omega
      have div : u/M=j-1 := by dsimp [u];rw [Nat.add_comm,Nat.mul_comm (j-1),Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt pre,Nat.zero_add]
      have mod : u%M=Project.previous M d r := by simp [u,Nat.add_mod,Nat.mod_eq_of_lt pre]
      rw [if_neg z]
      change (model K M ds x i || (decide (Project.shift M d r ≤ i) && model K M ds u (i-Project.shift M d r)))=model K M (d::ds) x i
      have cu : u<(K+1)*M := ch
      simp only [model,if_pos valid,if_pos cu,div,mod]
      change ((whole ds j).testBit (M*i+r) || decide (Project.shift M d r ≤ i) && (whole ds (j-1)).testBit (M*(i-Project.shift M d r)+Project.previous M d r))=
        (whole (d::ds) j).testBit (M*i+r)
      generalize h : j=t at *
      cases t with
      | zero => contradiction
      | succ t =>
        simp only [whole,Nat.add_one_sub_one,Nat.testBit_or]
        rw [shift_bit (d:=d) (r:=r) mp hr]
  · have off : (circuit K M d)[x]?=none := List.getElem?_eq_none (by simp [circuit];omega)
    simp [rawNext,off,model,in_,n] at *

theorem initial (K M : ℕ) (mp : 0<M) : Enc [1] (model K M []) root root := by
  have eq (x q : ℕ) : model K M [] x q=decide (x=0 ∧ q=0) := by
    apply Bool.eq_iff_iff.mpr
    by_cases valid : x<(K+1)*M
    · simp only [model,if_pos valid,whole,decide_eq_true_eq]
      by_cases zero : x/M=0
      · simp only [if_pos zero,Nat.testBit_one_eq_true_iff_self_eq_zero]
        have rep:=Nat.div_add_mod x M
        have nz:=Nat.ne_of_gt mp
        simp [zero] at rep
        constructor
        · intro e
          have mq : M*q=0 := by omega
          have qq:= (Nat.mul_eq_zero.mp mq).resolve_left nz
          exact ⟨by omega,qq⟩
        · rintro ⟨rfl,rfl⟩;simp
      · simp only [if_neg zero,Nat.zero_testBit,Bool.false_eq_true,false_iff,not_and]
        intro h;subst x;simp at zero
    · have x0 : x≠0 := by intro bad;subst x;exact valid (Nat.mul_pos (Nat.succ_pos _) mp)
      simp [model,valid,x0]
  intro j q
  rw [eq]
  cases j with
  | zero =>
    cases q with
    | zero => simp [select,root,Mem,pull,test,val]
    | succ q => simp [select,root,Mem,pull,test,val];apply Bool.eq_false_iff.mpr; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ j => simp [select,root,Mem,pull,test,val]
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net
private theorem floor_eq {M L t : ℕ} (mp : 0<M) (lt_ : t<M) :
    Project.width M L ((L+t)%M)=(L+t)/M := by
  let r:=(L+t)%M
  let a:=(L+t)/M
  have rp : r<M := Nat.mod_lt _ mp
  have decomp : r+M*a=L+t := Nat.mod_add_div _ _
  change Project.width M L r=a
  apply le_antisymm
  · by_contra! ne
    have z:=(Project.width_iff mp rp).mp ne
    omega
  · by_contra! ne
    have z : ¬M*(Project.width M L r)+r<L := by
      intro bad;exact Nat.lt_irrefl _ ((Project.width_iff mp rp).mpr bad)
    have e:=Nat.mul_le_mul_left M (show Project.width M L r+1≤a by exact ne)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
end PrimeFourthUniversal.Cross.Net

namespace PrimeFourthUniversal.Cross.Net.Segment
open PrimeFourthWindows PrimeFourthChunks PrimeFourthWide
def Describes (K M L R r w : ℕ) := ∀ i,w.testBit i =
    (decide (i<Project.width M R r-Project.width M L r) &&
    (whole FullCountInput.inputs.reverse K).testBit (M*(Project.width M L r+i)+r))

theorem fits {K M L R r w : ℕ} (s : Describes K M L R r w) : w < 2^(Project.width M R r-Project.width M L r) := by
  have eq : capWord w (Project.width M R r-Project.width M L r)=w := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<Project.width M R r-Project.width M L r
    · simp [cap_bit,inside]
    · simp [cap_bit,inside,s i]
  rw [←eq]
  exact cap_fit _ _
end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthChunks PrimeFourthCover.Moving

def support (K d : ℕ) (s : Layer) : Layer :=
  let a:=s.toArray
  (List.range (K+1)).map fun j=>
    if j=0 then (a[j]?.getD (0,0)) else hull (a[j]?.getD (0,0)) (translated d (a[j-1]?.getD (0,0)))

def Bounds (K : ℕ) (ds : List ℕ) (s : Layer) :=
  ∀ j ≤ K,∀ q,(whole ds j).testBit q=true → Mem (select s j) q

private theorem in_hull {a b : Box} {i : ℕ} (h : Mem a i ∨ Mem b i) : Mem (hull a b) i := by
  by_cases za : a.2=0
  · rw [hull,if_pos za]
    rcases h with h|h
    · unfold Mem at h;omega
    · exact h
  by_cases zb : b.2=0
  · rw [hull,if_neg za,if_pos zb]
    rcases h with h|h
    · exact h
    · unfold Mem at h;omega
  · rw [hull,if_neg za,if_neg zb]
    change min a.1 b.1 ≤ i ∧ i < min a.1 b.1+(max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
    unfold Mem at h;omega

theorem root_bound (K : ℕ) : Bounds K [] root := by
  intro j _ q h
  cases j with
  | zero=>simp [whole,Nat.testBit_one_eq_true_iff_self_eq_zero] at h;subst q;change 0 ≤ 0 ∧ 0 < 1;decide
  | succ j=>simp [whole] at h

theorem progress {K : ℕ} {ds : List ℕ} {s : Layer} (d : ℕ) (bound : Bounds K ds s) : Bounds K (d::ds) (support K d s) := by
  intro j hj q h
  have member : j < K+1 := by omega
  simp only [select,support,List.getElem?_map,List.getElem?_range,member,decide_true,Option.map_some,Option.getD_some,
    List.getElem?_toArray,if_pos] 
  cases j with
  | zero=>
    simpa [select] using bound 0 (by omega) q h
  | succ j=>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    apply in_hull
    simp only [whole,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with left|⟨lo,right⟩
    · exact Or.inl (bound _ hj q left)
    · have z:=bound j (by omega) (q-d) right
      right
      change (select s j).1+d ≤ q ∧ q < (select s j).1+d+(select s j).2
      unfold Mem at z
      omega

def projection (M r : ℕ) (s : Box) : Box :=
  (Project.width M s.1 r,Project.width M (s.1+s.2) r-Project.width M s.1 r)

theorem project_bound {M r q : ℕ} {s : Box} (mp : 0 < M) (rp : r < M) (h : Mem s (M*q+r)) :
    Mem (projection M r s) q := by
  have top := (Project.width_iff mp rp).mpr h.2
  have bot : Project.width M s.1 r ≤ q := by
    by_contra! low
    exact (not_lt_of_ge h.1) ((Project.width_iff mp rp).mp low)
  unfold Mem projection
  omega
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

abbrev Meta := ℕ×Box
abbrev Item := Meta×ℕ
abbrev Note := Meta×ℕ×ℕ
def absent : Item := ((0,(0,0)),0)
def metaBox (M : ℕ) (s : Layer) (x : ℕ) : Box := projection M (x%M) (select s (x/M))
def Reliable (K M : ℕ) (ds : List ℕ) (v : Item) :=
  ∀ q,pull v.1.2 v.2 q=(test v.1.2 q && model K M ds v.1.1 q)
def Good (K M : ℕ) (ds : List ℕ) (st : List Item) := ∀ v∈st,Reliable K M ds v
def pick (st : List Item) (i : ℕ) : Item := ((absent::st).toArray[i]?).getD absent

theorem fallback (K M : ℕ) (ds : List ℕ) : Reliable K M ds absent := by
  intro q;simp [absent,pull,test]
theorem selected {K M : ℕ} {ds : List ℕ} {st : List Item} (h : Good K M ds st) (i : ℕ) :
    Reliable K M ds (pick st i) := by
  unfold pick
  rw [List.getElem?_toArray]
  cases eq : (absent::st)[i]? with
  | none=>exact fallback K M ds
  | some a=>
    have member:=List.mem_of_getElem? eq
    rcases List.mem_cons.mp member with rfl|mem
    · exact fallback K M ds
    · exact h _ mem

def permitted (d : ℕ) (span box target : Box) :=
  inside (meet (translated d span) target) (translated d box)

private theorem subset_self (s : Box) : inside s s=true := by simp [inside]

theorem correct_input {K M : ℕ} {ds : List ℕ} {s : Layer} (mp : 0 < M) (bound : Bounds K ds s)
    {x d : ℕ} {v : Item} (rel : Reliable K M ds v) (id : v.1.2.2=0 ∨ v.1.1=x)
    (empty : v.1.2.2=0 → v.2=0)
    {dst : Box} (pass : permitted d (metaBox M s x) v.1.2 dst=true)
    {q : ℕ} (inside_ : Mem dst q) :
    (read dst v.1.2 d v.2).testBit (q-dst.1) =
      (decide (d≤q) && model K M ds x (q-d)) := by
  apply PrimeFourthUniversal.Cross.Net.source (a:=metaBox M s x) (b:=translated d (metaBox M s x)) _ _ inside_
  · intro i
    constructor
    · intro hit
      by_cases good : x<(K+1)*M
      · have j : x/M≤K := by
          have h:=(Nat.div_lt_iff_lt_mul mp).mpr good
          omega
        apply project_bound mp (Nat.mod_lt _ mp)
        exact bound _ j _ (by simpa [model,good] using hit)
      · simp [model,good] at hit
    · rcases id with zero|fixed
      · simp [pull,test,zero,empty zero]
      · rw [←fixed];exact rel i
  · exact Bool.and_eq_true_iff.mpr ⟨subset_self _,pass⟩

def labelOK (v : Meta) (x : ℕ) := decide (v.2.2=0 ∨ v.1=x)
def edge (K M d x : ℕ) : Edge :=
  (x,if x/M=0 then (K+1)*M else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
theorem at_edge {K M d x : ℕ} (valid : x<(K+1)*M) : (circuit K M d)[x]?=some (edge K M d x) := by
  simp [circuit,edge,List.getElem?_range,valid]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows

private theorem indexed {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (i : ℕ) :
    v.2.testBit i=(decide (i<v.1.2.2) && model K M ds v.1.1 (v.1.2.1+i)) := by
  simpa [pull,test] using h (v.1.2.1+i)
private theorem zero {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (em : v.1.2.2=0) :
    v.2=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [indexed h,em]

def allowed (K M d : ℕ) (s : Layer) (dest a b : Meta) :=
  let e:=edge K M d dest.1
  decide (dest.1<(K+1)*M) && labelOK a e.1 && labelOK b e.2.1 &&
    permitted 0 (metaBox M s e.1) a.2 dest.2 &&
    permitted e.2.2 (metaBox M s e.2.1) b.2 dest.2

def update (K M d : ℕ) (dst : Meta) (a b : Item) : Item :=
  let e:=edge K M d dst.1
  (dst,capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2)

theorem update_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {dst : Meta} {a b : Item}
    (mp : 0<M) (bound : Bounds K ds s) (ha : Reliable K M ds a) (hb : Reliable K M ds b)
    (ok : allowed K M d s dst a.1 b.1=true) : Reliable K M (d::ds) (update K M d dst a b) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,labelOK] at ok
  obtain ⟨⟨⟨⟨inside_,la⟩,lb⟩,pa⟩,pb⟩:=ok
  intro q
  let e:=edge K M d dst.1
  have eq:=congrFun (congrFun (circuit_model K M d mp ds) dst.1) q
  simp only [rawNext,at_edge inside_,Option.map_some,Option.getD_some,gate] at eq
  change pull dst.2 (capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2) q=_
  by_cases left : dst.2.1≤q
  · simp only [pull,decide_eq_true left,Bool.true_and,cap_bit,unionWord_eq,Nat.testBit_or]
    by_cases right : q<dst.2.1+dst.2.2
    · have mem : Mem dst.2 q:=⟨left,right⟩
      have l:=correct_input mp bound ha la (zero ha) pa mem
      have r:=correct_input mp bound hb lb (zero hb) pb mem
      simp only [Nat.zero_le,decide_true,Bool.true_and,Nat.sub_zero] at l
      change ( _ && decide (q-dst.2.1<dst.2.2))=(test dst.2 q && model K M (d::ds) dst.1 q)
      rw [l,r,decide_eq_true (show q-dst.2.1<dst.2.2 by omega),Bool.and_true,show test dst.2 q=true from decide_eq_true ⟨left,right⟩,Bool.true_and,←eq]
    · have out : ¬q-dst.2.1<dst.2.2 := by omega
      simp [test,out,right,update]
  · simp [pull,test,left,update]

def previous (st : List Item) := (absent::st).toArray
def valueAt (st : Array Item) (j : ℕ) := st[j]?.getD absent
def execute (K M d : ℕ) (st : List Item) (ops : List Note) :=
  let a:=previous st
  ops.map fun z=>update K M d z.1 (valueAt a z.2.1) (valueAt a z.2.2)

def checkNotes (K M d : ℕ) (s : Layer) (old : List Meta) (ops : List Note) :=
  let a:=(absent.1::old).toArray
  ops.all fun z=>allowed K M d s z.1 (a[z.2.1]?.getD absent.1) (a[z.2.2]?.getD absent.1)

private theorem correspondence (st : List Item) (i : ℕ) :
    (pick st i).1=((absent.1::st.map Prod.fst).toArray[i]?.getD absent.1) := by
  simp only [pick,List.getElem?_toArray]
  rw [←List.map_cons (f:=Prod.fst),List.getElem?_map]
  cases (absent::st)[i]? <;> rfl

theorem new_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {st : List Item} {ops : List Note}
    (mp : 0<M) (bound : Bounds K ds s) (before : Good K M ds st)
    (ok : checkNotes K M d s (st.map Prod.fst) ops=true) : Good K M (d::ds) (execute K M d st ops) := by
  intro v mem
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp mem
  have ck:=List.all_eq_true.mp ok _ zm
  change allowed K M d s z.1 _ _=true at ck
  rw [←correspondence,←correspondence] at ck
  exact update_good mp bound (selected before _) (selected before _) ck

theorem output_meta (K M d : ℕ) (st : List Item) (ops : List Note) :
    (execute K M d st ops).map Prod.fst=ops.map Prod.fst := by simp [execute,update,List.map_map,Function.comp_def]
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks
abbrev Round := ℕ×List Note

def start : List Item := [((0,(0,1)),1)]
def eval (K M : ℕ) : List Round → List Item → List Item
  | [],st=>st
  | (d,ops)::ds,st=>eval K M ds (execute K M d st ops)

def audit (K M : ℕ) : List Round → Layer → List Meta → Bool
  | [],_,_=>true
  | (d,ops)::ds,s,old=>checkNotes K M d s old ops && audit K M ds (support K d s) (ops.map Prod.fst)

theorem audit_sound {K M : ℕ} (mp : 0<M) (xs : List Round) {s : Layer} {ds : List ℕ} {st : List Item}
    (h : Bounds K ds s) (g : Good K M ds st) (ok : audit K M xs s (st.map Prod.fst)=true) :
    Good K M ((xs.map Prod.fst).reverse++ds) (eval K M xs st) := by
  induction xs generalizing s ds st with
  | nil=>simpa [eval] using g
  | cons u us ih=>
    obtain ⟨d,ops⟩:=u
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    have rest:=ih (progress d h) (new_good mp h g a) (by rwa [output_meta])
    simpa [eval,List.reverse_cons,List.append_assoc] using rest

private theorem initial_good (K M : ℕ) (mp : 0<M) : Good K M [] start := by
  intro v hv
  simp only [start,List.mem_singleton] at hv
  subst v
  intro q
  exact (initial K M mp 0 q).2

def result (K M : ℕ) (xs : List Round) : Item := (eval K M xs start).headD absent

private theorem final_good {K M : ℕ} (mp : 0<M) (xs : List Round) (ok : audit K M xs root (start.map Prod.fst)=true) :
    Reliable K M (xs.map Prod.fst).reverse (result K M xs) := by
  have all:=audit_sound mp xs (root_bound K) (initial_good K M mp) ok
  rw [List.append_nil] at all
  unfold result
  cases e : eval K M xs start with
  | nil=>exact fallback _ _ _
  | cons a as=>exact all a (by simp [e])

def lastMeta : List Round → Meta
  | []=>((0,(0,1)):Meta)
  | xs=>((xs.getLast?.map Prod.snd).getD []).head?.map Prod.fst |>.getD absent.1

theorem meta_end {K M : ℕ} (xs : List Round) (st : List Item) :
    (eval K M xs st).map Prod.fst =
      (xs.getLast?.map (fun u=>(u.2.map Prod.fst))).getD (st.map Prod.fst) := by
  induction xs generalizing st with
  | nil=>rfl
  | cons u us ih=>
    rcases u with ⟨d,ops⟩
    simp only [eval,ih,output_meta]
    cases us <;> rfl

private theorem head_meta (st : List Item) : (st.headD absent).1=(st.map Prod.fst).headD absent.1 := by cases st <;> rfl

theorem read_result {K M L R r : ℕ} {xs : List Round} (mp : 0<M) (rp : r<M)
    (weights : xs.map Prod.fst=FullCountInput.inputs)
    (ok : audit K M xs root (start.map Prod.fst)=true)
    (tail : ((xs.getLast?.map (fun u=>u.2.map Prod.fst)).getD (start.map Prod.fst)).headD absent.1 =
      (K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r))) :
    Segment.Describes K M L R r (result K M xs).2 := by
  have good:=final_good mp xs ok
  have m : (result K M xs).1=(K*M+r,(Project.width M L r,Project.width M R r-Project.width M L r)) := by
    rw [result,head_meta,meta_end,tail]
  rw [weights] at good
  intro i
  let off:=Project.width M L r
  have e:=good (off+i)
  simp only [m] at e
  have idx : K*M+r < (K+1)*M := by rw [Nat.add_mul,Nat.one_mul];omega
  have dv : (K*M+r)/M=K := by rw [Nat.add_comm,Nat.mul_comm K,Nat.add_mul_div_left _ _ mp,Nat.div_eq_of_lt rp,Nat.zero_add]
  have md : (K*M+r)%M=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt rp]
  simpa [pull,test,off,model,idx,dv,md] using e
end PrimeFourthUniversal.Cross.Net.Local

namespace PrimeFourthUniversal.Cross.Net.Segment
open Finset PrimeFourthWindows PrimeFourthWindows.SplitCount PrimeFourthWide PrimeFourthChunks PrimeFourthBand
open scoped Classical

theorem card_model {w len : ℕ} {P : ℕ→Prop} (fit : w<2^len) (size : len<4294967295)
    (matches_ : ∀ i<len,w.testBit i=true ↔ P i) :
    ((range len).filter P).card=ones len w := by
  have eq : (range len).filter P=bits w := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,mem_bits]
    constructor
    · rintro ⟨hi,h⟩;exact (matches_ i hi).mpr h
    · intro lit
      have inside_ : i<len := by
        by_contra! out
        have zero:=Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) out))
        rw [zero] at lit
        contradiction
      exact ⟨inside_,(matches_ i inside_).mp lit⟩
  rw [eq,card_bits,ones_eq _ _ fit size]

theorem pair_rep {Q j k r : ℕ} (lt : r<240) (lim : 240*Q+r≤340250525752)
    (opts : options r=[(j,0),(k,0)]) :
    OMA.S_oeis_a121571.Rep (240*Q+r) ↔
      (whole FullCountInput.inputs.reverse j).testBit Q=true ∨ (whole FullCountInput.inputs.reverse k).testBit Q=true := by
  rw [option_whole lt lim,opts,FullCountInput.same]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨t,h,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,yes⟩
    · exact Or.inl (by simpa using yes)
    · exact Or.inr (by simpa using yes)
  · rintro (yes|yes)
    · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using yes⟩
    · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using yes⟩

theorem class_count {L R M t j k r a b len : ℕ} (mp : 0<M) (tr : t<M)
    (sa : Describes j M L R ((L+t)%M) a) (sb : Describes k M L R ((L+t)%M) b)
    (lenEq : Project.width M R ((L+t)%M)-Project.width M L ((L+t)%M)=len)
    (bounds : ∀ i<len,240*(L+(M*i+t))+r≤340250525752) (rp : r<240)
    (opts : options r=[(j,0),(k,0)]) (size : len<4294967295) :
    ((range len).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(L+(M*i+t))+r))).card=ones len (unionWord a b) := by
  have fit : unionWord a b<2^len := by
    rw [unionWord_eq,←lenEq];exact Nat.or_lt_two_pow (fits sa) (fits sb)
  apply card_model fit size
  intro i hi
  have hz:=PrimeFourthUniversal.Cross.Net.floor_eq (L:=L) mp tr
  have value:=Nat.mod_add_div (L+t) M
  have id : M*(Project.width M L ((L+t)%M)+i)+(L+t)%M=L+(M*i+t) := by rw [Nat.mul_add,hz];omega
  rw [unionWord_eq,Nat.testBit_or,sa i,sb i,lenEq,decide_eq_true hi,Bool.true_and,id,Bool.or_eq_true,pair_rep rp (bounds i hi) opts]
  simp

end PrimeFourthUniversal.Cross.Net.Segment

namespace PrimeFourthUniversal.Cross.Net.Local

private def readVar : ℕ → ℕ → ℕ × ℕ
  | 0, s => (s % 128, s >>> 8)
  | n+1, s =>
    if s % 256 < 128 then (s % 128,s >>> 8) else
      let v := readVar n (s >>> 8)
      (s % 128 + 128*v.1,v.2)

private def deltaField (format s old : ℕ) : ℕ × ℕ :=
  let code := format % 256
  let v := if code < 64 then (s % (2^code),s >>> code)
    else if code = 64 then readVar 5 s
    else if s%2 = 0 then (format / 256,s >>> 1)
    else let w := code-65; ((s >>> 1) % (2^w),s >>> (w+1))
  (if v.1%2=0 then old+v.1/2 else old-(v.1/2+1),v.2)

private def unpackFrom (a b c d e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Note
  | 0,_,_,_,_,_,_ => []
  | n+1,s,x,lo,len,l,r =>
    let X := deltaField a s x
    let A := deltaField b X.2 lo
    let B := deltaField c A.2 len
    let I := deltaField d B.2 l
    let J := deltaField e I.2 r
    ((X.1,(A.1,B.1)),I.1,J.1) :: unpackFrom a b c d e n J.2 X.1 A.1 B.1 I.1 J.1

def unpackNotes (n a b c d e s : ℕ) : List Note := unpackFrom a b c d e n s 0 0 0 0 0

end PrimeFourthUniversal.Cross.Net.Local
/-! Expose the exact representation cardinality of each arithmetic progression in this subtotal. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical

def H1 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card=6666680

def H2 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card=6648610

def H3 : Prop := ((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card=6613487

private theorem add_counts {v6 v7 v8 : ℕ} (p6 : v6=6666680) (p7 : v7=6648610) (p8 : v8=6613487) : v6+v7+v8=19928777 := by omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  exact add_counts (v6:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+6))+87))).card) (v7:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+7))+87))).card) (v8:=((range 6697415).filter (fun j=>Rep (240*(1330644130+(13*j+8))+87))).card) h1 h2 h3
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q6x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q6x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q6x2 : List Note := unpackNotes 26 582 69 70 582 70 0x504305040a082410917b02fa28c28205040a08bc1028235dc3c800051800000000c18280084ba8281
private def o6q6x3 : List Note := unpackNotes 36 582 70 71 583 582 0x2004560412041920209021a02004008e7393a4005e048240050c000000544590201818050c080200802008020080200802ca2ea08281
private def o6q6x4 : List Note := unpackNotes 42 582 71 72 584 582 0x223010480848041202066f31eafc51002b01848141920241a0003914800bc090189000a0c00000054b264080603005060401004010040100401004015085d410281
private def o6q6x5 : List Note := unpackNotes 44 582 72 73 584 582 0x8c69d27530800f824048066f223b8a2000270140c9012018d0001c89252000158240180140c00000064951902008060180080200802008020080200ac20ba820281
private def o6q6x6 : List Note := unpackNotes 44 582 72 74 579 582 0x31107530800f8240480503379006e2880009c0281920241a006001c885290000ac120006000000325546408020180600200802008020080200802e14175040281
private def o6q6x7 : List Note := unpackNotes 44 582 72 75 579 581 0xd03ba98400024000503362072e2880000028192068018d0000145290000031209000140c00000049ba8c82010080281820100804020100804060061274175080281
private def o6q6x8 : List Note := unpackNotes 44 582 72 76 579 582 0x6254c2003e090120050337907cb8a2000270028192024006340007236929000001958240002818000000c9234640802018060020080200802008020080295d05d4100281
private def o6q6x9 : List Note := unpackNotes 44 582 72 76 579 582 0xc4183530800f8240480140cde463ae2880009c00a0648090018d0001c91f4a40002b0480018000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q6x10 : List Note := unpackNotes 44 582 72 77 579 582 0xc42e5a9841181209012002819bc8862e28801581200281920241a000c00392504a4005e04824001800140c00000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q6x11 : List Note := unpackNotes 44 582 72 77 579 581 0x343f9a98400024000140cd891eae288000000a06480031a0d00003814a400006012090000503000000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q6x12 : List Note := unpackNotes 44 582 72 78 579 581 0xd117b5308000480018000a066c46deb8a20000300000a06481a0d000021f25200009048000140c00000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q6x13 : List Note := unpackNotes 44 582 72 78 579 582 0x311b035308230240018901200140cde485ab8a2000032b02400281920241a00039309a5200001978120900002818000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q6x14 : List Note := unpackNotes 44 582 72 79 579 582 0xc441e6a6104604800189012000a066f2300ae28801581201920241a0003927612900178120006240000503000000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q6x15 : List Note := unpackNotes 44 582 72 79 579 582 0x188be4d4c2003e09012019bc938cb8a200027000503240480018d0001c9e469480005609000180005030000001945451902008060180080200802008020080200b27282ea0800281
private def o6q6x16 : List Note := unpackNotes 44 582 72 79 579 582 0x3126dda9841181209012000a066f27882e288015812000a06480900031a00039453529001781209000180005030000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q6x17 : List Note := unpackNotes 44 582 72 80 579 581 0x3478135308000480019b12276b8a200000005032400031a0d00003264948000018048240000281800000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q6x18 : List Note := unpackNotes 44 582 72 80 579 581 0xd2258d4c200012000180002819b13240b8a200000c00000a06481a0d00003f8e94800024120000140c0000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q6x19 : List Note := unpackNotes 44 582 72 80 579 581 0x18d3224d4c200018002400002819b13f6ab8a20000000503240d0680000018470a94800024120000140c00000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q6x20 : List Note := unpackNotes 44 582 72 81 579 582 0x1988fd435308000018f824048000a066f246e6b8a2000000327000140c90120d0001c985da520000001958240000140c00000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q6x21 : List Note := unpackNotes 44 582 72 81 579 582 0xcc48d95a984118120900006120002819bc9854ae288015812000281920000c241a000393b624a4005e0482400018000140c000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q6x22 : List Note := unpackNotes 44 582 72 82 579 582 0xc46134d4c2003e09012000140cde4769eb8a2000270000a0648090680001800724e854a40002b048000180000a06000000326ed2464080201806002008020080200802008028247417504000281
private def o6q6x23 : List Note := unpackNotes 44 582 72 82 579 581 0x68ed05a9840002400000a066c49ce4b8a20000000140c9000031a0d000037672520000000c482400000a060000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q6x24 : List Note := unpackNotes 44 582 72 82 579 582 0xc49cc8d4c2003e09012000140cde4dd76b8a2000270000a06480900006340007282404a400000019582400000a06000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q6x25 : List Note := unpackNotes 44 582 72 82 579 581 0x34dd5ad4c20001200066c5045cb8a2000000180000a06481a0d00004670a520000000c482400000a0600000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q6x26 : List Note := unpackNotes 44 582 72 82 579 582 0x31410fb530823024120000612000140cde5199eb8a20056048000503240000c241a00039520a2520000019781209000002818000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q6x27 : List Note := unpackNotes 44 582 72 83 579 582 0x6246603530800f8240480002819bc94802b8a20002700005032400006120d0001c961649480005609000018000050300000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q6x28 : List Note := unpackNotes 44 582 72 83 579 581 0x34a3f36a6100009000018000050336258502e288000000028192000031a0d0000330692900000003120900000140c0000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q6x29 : List Note := unpackNotes 44 582 72 83 579 582 0xc4b0916a6104604824048066f266042e2880158120000a06480000c241a00039516ad2900000065e0482400000503000000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q6x30 : List Note := unpackNotes 44 582 72 83 579 582 0xc4cbf96a6104604824048066f2a2ccae28801581201920241a000395c2b9290017812000062400000503000000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q6x31 : List Note := unpackNotes 44 582 72 84 579 582 0xc4a2c5353082302412024033792e138b8a20056048000140c9012000031a000393720894800bc090000189000000a060000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q6x32 : List Note := unpackNotes 44 582 72 84 579 581 0xd2e11ad4c20001200066c4dc792e288000006481a0d00003a6ae94800000180482400000281800000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q6x33 : List Note := unpackNotes 44 582 72 84 579 581 0xd371c6d4c20000000624000002819b13a68ab8a2000000c000000a06481a0d00004d21c948000241200000140c000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q6x34 : List Note := unpackNotes 44 582 72 84 579 582 0x313a66cd4c208c09000018901200005033794d1fab8a2000000cac090000281920241a00039515ba9480000019781209000000a060000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q6x35 : List Note := unpackNotes 44 582 72 84 579 582 0x18a68ee6a61001f0480000612000050337951596b8a200027000028192000018483400072be299290000ac1200001800002818000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q6x36 : List Note := unpackNotes 44 582 72 85 579 582 0xc4a2af1a9841181209012019bc97c4a2e288015812000028192024000031a00039373c54a4005e048240000180000140c00000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q6x37 : List Note := unpackNotes 44 582 72 85 579 582 0x1897c42b530800f8240480000a066f26e764b8a2000270000140c90120d000006001c9e6e2a52000158240000180000140c00000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q6x38 : List Note := unpackNotes 44 582 72 85 579 581 0x34dce91a9840002400000140cd89e6d92e28800000000a0648000031a0d0000461714a400000003120900000050300000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q6x39 : List Note := unpackNotes 44 582 72 85 579 582 0xc4f3691a9841181209012019bca30afae28801581200002819200000c241a000395054e4a400000065e0482400000140c000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q6x40 : List Note := unpackNotes 44 582 72 85 579 582 0x18a30a83530800f8240480000a066f2a0a76b8a2000270000140c9000006120d0001ca9fdc252000158240000180000140c00000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q6x41 : List Note := unpackNotes 44 582 72 85 579 582 0x18a8296b530800f8240480000a066f2a7f4ab8a2000270000140c90120d000006001cb411b25200015824000c00000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q6x42 : List Note := unpackNotes 44 582 72 85 579 582 0xc54fe5da984118120901200002819bcb4111ae2880158120000281920241a00000c00396c91b4a4005e048240000180000140c00000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q6x43 : List Note := unpackNotes 44 582 72 86 579 582 0xc4d042ad4c2003e090120000140cde4d9210b8a20002700000a064809068000018007275da84a40002b04800001800000a06000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q6x44 : List Note := unpackNotes 44 582 72 86 579 582 0x313647d3530800f82404800005033793aecaae2880009c0000281920241a000006001c9eada1290000ac120006000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q6x45 : List Note := unpackNotes 44 582 72 86 579 582 0x189d761da98411812090120000140cde4f56aab8a200560480000503240483400000c00394d8cb252002f02412000006000002818000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q6x46 : List Note := unpackNotes 44 582 72 86 579 581 0x69ead1da98400024000000a066c536306b8a200000000140c90000031a0d000060c11a520000001804824000000a06000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q6x47 : List Note := unpackNotes 44 582 72 86 579 581 0xd4d8bab53080004800001800000a066c583022b8a200000030000000a06481a0d000067e2a2520000904800000140c0000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q6x48 : List Note := unpackNotes 44 582 72 86 579 581 0x18d60c01b53080000180024000000a066c59f884b8a200000000140c90341a0000000186b9862520000904800000140c0000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q6x49 : List Note := unpackNotes 44 582 72 87 579 582 0xc4cfc356a61000001918120901200000a066f26b97d2e2880000006560480000281920241a0003939a7f529000000065e04824000000503000000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q6x50 : List Note := unpackNotes 44 582 72 87 579 582 0xc4d72ec6a61046048000018901200000a066f2734f5ae28801581201920241a000393fd40d290017812000006240000005030000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q6x51 : List Note := unpackNotes 44 582 72 87 579 582 0x189cd3b8d4c2003e09012019bc9fe9e2b8a2000270000050324048000018d0001ca0fef49480005609000001800000503000000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q6x52 : List Note := unpackNotes 44 582 72 87 579 582 0x627fa713530800f82404800002819bca0feceb8a200027000005032404834000006001ca6d2a6948000560900030000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q6x53 : List Note := unpackNotes 44 582 72 87 579 582 0x3141fd65a984118120901200000a066f29b4a02e28801581200000a06480906800000c003955572d29001781209000001800000503000000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q6x54 : List Note := unpackNotes 44 582 72 87 579 582 0x629b4993530800f82404800002819bcaaab70b8a200027000005032404834000006001caecbfa948000560900000180000050300000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q6x55 : List Note := unpackNotes 44 582 72 87 579 582 0x315556a9a984118120901200000a066f2bb2f52e28801581200000a0648090000031a00039666e65290017812090000018000005030000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q6x56 : List Note := unpackNotes 44 582 72 87 579 581 0x35765dc6a61000090003362ccdc3ae28800000000281920000031a0d00006982fd290000000601209000000140c0000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q6x57 : List Note := unpackNotes 44 582 72 87 579 582 0x62ccdbc3530800f82404800002819bcb4c158b8a2000270000050324000006120d0001cb995de94800000001958240000005030000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q6x58 : List Note := unpackNotes 45 582 90 90 584 582 0x4d6cb0283b2c0a0d9b4d3bdd23472c0a62aa08c090480900000033790e656ea000038a20056048000005000000c9000000309068000e43cfc028000052002f024120000006000000280000060000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q6x59 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366a4f2746fcb0298aa8000480000018000000a0000019b10f3ef7a000038a20000000001400000324000000c683400003ebd408000052000000018048240000000a000001800000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q6x60 : List Note := unpackNotes 45 582 90 90 579 581 0x612c0a0ecb028366a4ef0e4bcb0298aa8000480000018000000a0000019b10faf472000038a20000000300000000a00000192068340000481694800005200009048000000140000030000000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q6x61 : List Note := unpackNotes 45 582 90 90 579 581 0x612c0a0ecb028366a4ed4d0dcb0298aa8000001800240000000a0000019b112059c2000038a200000000014000003240d068000000006056e2b4800005200009048000000140000030000000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q6x62 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b35271f9dce5814c554000240000000a0000019b115b8a3a000038a200000000014000003240d06800000000605b80ca800005200009048000000140000030000000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q6x63 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cda4d52799cb0298aa80000019181209012000001400000337916e029a000038a2000000032b02400000280000064809068000e45de13280000520000000197812090000000280000060000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q6x64 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366a4d08983cb0298aa8000001800240000000a0000019b1177843a000038a20000000300000000a0000019206834000062c57c8000052000000018048240000000a000001800000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q6x65 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369338a46f2c0a62aa08c09000000624048000005000000cde462c55880000e28801581200000064809068000e475690e80000520000000197812090000000280000060000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q6x66 : List Note := unpackNotes 45 582 90 90 579 582 0x94b028332c0a0d9b499289a396053155001f0480900000033791d5a3aa000038a200027000000a000001920000006120d0001c8fc50cd00000a40002b0480000018000000a0000018000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q6x67 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cda4b6a141cb0298aa800f824048000005000000cde47e284080000e2880009c000002800000648090680000018007246e7eb40000290000ac12000000018000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q6x68 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b35256f0f4e5814c554000240000000a0000019b12373ec2000038a200000000014000003240d0000006340000911c148000052000000000c48240000000a0000018000000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q6x69 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369278e9e72c0a62aa003e0901200000140000033792446fba000038a200027000000a000001920240000018d0001c92fc14d00000a4000000001958240000000a0000018000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q6x70 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366d24d771de5814c5541181209012000001400000337925f8202000038a20056048000005000000c9000000309068000e4a278428000052002f024120000006000000280000060000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q6x71 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369250a6a72c0a62aa003e090120000014000003379289e072000038a200027000000a000001920241a0000006001c962e2dd00000a40002b0480000018000000a0000018000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q6x72 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366d244c906e5814c554118120901200000140000033792c5c522000038a20056048000005000000c9012000000c68000e4bd55ae8000052002f024120000006000000280000060000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q6x73 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9a91ea63872c0a62aa00012000000019b12f5562a000038a20000000001400000324000000c68340000c9d0708000052000000018048240000000a00000180000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q6x74 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cda46eb4a1cb0298aa82302412024000000cde4c9d04c80000e28801581200000064809068000e4d2784c80000520000000197812090000000280000060000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q6x75 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9b48c473bf96053155001f048090000003379349e0a2000038a200027000000a000001920000006120d0001c9bff19100000a40002b0480000018000000a0000018000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q6x76 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369166480f2c0a62aa08c0904809000000337937fe292000038a20056048000005000000c9012000000c68000e4f2f8f28000052002f024120000006000000280000060000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q6x77 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369130461f2c0a62aa003e0901200000140000033793cbe332000038a200027000000a000001920241a0000006001c9f9d3dd00000a40002b0480000018000000a0000018000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q6x78 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b3521c88aee5814c554000240000000a0000019b13f3a722000038a20000000001400000324000000c6834000111b5608000052000000000c48240000000a000001800000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q6x79 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3690bc81872c0a62aa003e090120000014000003379446d4ea000038a200027000000a000001920240000018d0001ca5af32900000a4000000001958240000000a0000018000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q6x80 : List Note := unpackNotes 45 582 90 90 579 582 0x252c0a0ecb028366d20d2a77e5814c554118120901200000140000033794b5e5ba000038a20056048000005000000c9000000309068000e53345b88000052002f024120000006000000280000060000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q6x81 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369005bd132c0a62aa003e0901200000140000033794cd164a000038a200027000000a000001920241a0000006001caa30c1d00000a40002b0480000018000000a0000018000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q6x82 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b352039db465814c554000240000000a0000019b154617a2000038a20000000001400000324000000c6834000157d5148000052000000000c48240000000a000001800000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q6x83 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369095eefb2c0a62aa08c0904809000000337955f53c2000038a20056048000005000000c9000000309068000e56b4a3280000520000000197812090000000280000060000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q6x84 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3690af2b132c0a62aa003e0901200000140000033795ad2832000038a200027000000a000001920000006120d0001caf16cd100000a40002b0480000018000000a0000018000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q6x85 : List Note := unpackNotes 45 582 90 91 579 582 0x9258141d960506cda41f9ff165814c554118120901200000066f27667b62000038a20c1d127015812000000a00000192024000000c68000e51132e5400002904a6dcec05e04824000000600000014000003000000154cc2a55000006408bb71af81800000180000005000000c081df7168081df7158080200802305b70a02305b70602008026e71782000002ea0800000281
private def o6q6x86 : List Note := unpackNotes 44 582 90 91 580 581 0x960506658141b352132b06b2c0a62aa00012000000019b1444cb4d00001c51094db9d80000000014000003240000006341a0000998548a00001482edc6be0000000c024120000000280000060060b6e140c16dc1800258cf2e6400001904b00ff9c08042d0be74000003041a34a8c08e4e43c811a0584f020e99a3604024125a9204824b51c080c000000c4b82fa9100000175
private def o6q6x87 : List Note := unpackNotes 43 582 90 91 580 581 0x2581419960506cd48617fdecb0298aa800048000000c000000280000066c5330a7f4000071442edc6be0000000c000000014000003240d182db851a182db83000319e5c480000521601ff38005a17cc89160f5d5121a0584f00e99a2e000001802092d4904125a8e00000000627430fa68000032484092663c08d02c2580000060869aeaf8128c571d02290e3a6045ad06bc081e69fb8133c75d502355458e04352e11c0839a5608126b687500000175
private def o6q6x88 : List Note := unpackNotes 38 582 90 91 580 582 0x124b0283b2c0a0d9b487e9922cb0298aa800f824000000612000000a0000019bcabe5c5280000e288824b51c00000000c9c0000014000003240490a92b68d0d02c278074cd1b01ab630ab880000520d5516380d4b84700e6958256398343224049331e0681612c000003034d757c1462b8e814871d302d6835e00f34fdc567a46ff6800003268324b4362c000003241d04eb8ce3410d35d5f019450b8ea24116b41af0103cd3f701200443100000175
private def o6q6x89 : List Note := unpackNotes 33 582 90 92 580 582 0x122581419960506cda4236ee132c0a62aa08c4125a92122092d47120000001848000001400000337963470fc80000e289144dd560079a7ee5633c75d50913fad858000006480e69582121a780891a0d02c278069aeaf81462b8e92c976d5e8800005248079a7ee0678ebaa36194f54b12e81cd2b045c340b096000001990fae6da80867685944c77596fe01a6babe2228c571d01d32b4ae5000005610642f46b146820d35d5f01912b8be900000179
private def o6q6x90 : List Note := unpackNotes 30 583 90 27 581 582 0x244b0283a58141b1b489a462f4b0298a540d35d5e0518ae387c56767042403cd3f6120bd1ac80000018dd592642c8000071223ade34500d35d5e0518ae389c39e78a40000031201e69fb090d3c0440d0526a4e013b5b6301f5cdb432384353800001489034d75781462b8e010726b490904079a7ec04293527800000302052744c02056f944020d0c9f616276b6c61a1f5cdb4031390757800000ce9
private def o6q6x91 : List Note := unpackNotes 30 583 93 28 583 582 0x23de941ddbf0cec5329401e69fb018a977012c0a0d8d242df468425814c52a034d75780a315c70073cf1584803cd3f601a7808c00000031be958888e800000e246b19dd3d78034d75780a315c7003935a38000000c4803cd3f61a0f98b640d01a193ec04ed6d8c03eb9b680aa624500000052241034d757808518ae380409940521208079a7ec040d0c9f20000003020293a26011206aa67812084ed6d8c041f5cdb402155ff26000000ce9
private def o6q6x92 : List Note := unpackNotes 25 583 64 28 580 582 0x6a68c93d5873b8b312828c571c002404c03cc1361291a3690b7d1a104d84a711503eb9b680118a7d38e00048e95597c004828c571c0024121aa860237592267a8a382a07d736d00029f4e380046330237b01120a315c700090358512800d01a193ec000149d13001112a04c2000100a178f8a09041f5cdb4000641ac28940068321bb8d280224191060827001a080a4e898000c876283b066d
private def o6q6x93 : List Note := unpackNotes 22 584 93 28 581 582 0x1a957e041c33b14c9281f5cdb41202601e612c0a0d86ca28c94aa12c0a628a8052744c04a813083e35a11ab0481f5cdb412090d543000000186d23436bf200000388a8052744c04a813082e2e4dec700000018481f5cdb400d6144a0d44210af341602a91070d0c12e680082f5f650000005212080a4e898040d6144a0d06214408a8000001585
private def o6q6x94 : List Note := unpackNotes 19 584 93 28 581 581 0x452afc08386762992503eb9b68026cd3204b028361a10bb0e409605314540293a260254098402e4dec90481f5cdb400d6144600000030d88c76834800000e22a0149d130912a04c20315f89d38000000c240fae6da020390ed6068406d7ec604055220e04304b9a006223b63d0000003d9d
private def o6q6x95 : List Note := unpackNotes 19 584 93 28 579 70 0x6a218ce370cec5324a280a4e898241366990258141b0d94679b35425814c51514055220e0a1825cd01f109990a82450149d130481ac288c00000061ac910c62d000000e22a015488380c12e6800f6b3798000000c240293a2600390ed60682ed7d7801652e8a025d234400980a68000003d9d
private def o6q6x96 : List Note := unpackNotes 19 584 93 28 579 69 0x4510c671b867629925280a4e89828303ffa04b028361a518b87450960531454a02a91070a1825cd00a1ed66f50494052744c140721db000000030d88e7bfee000000e22a015488380c12e6800a4a6fb8000000c240293a260065747c068100e9f401652e8a025d234400980a68000003d9d
private def o6q6x97 : List Note := unpackNotes 17 584 64 28 580 581 0x8a218ce35873b8b30940293a260002ca31c81361291a1a1397ac704d84a710a8055220e0006097340000a4a6fc80048052744c000195d1f8043623729a123815080aa441c0019065747e010d080a4e89800190156ad40011082ca5d1400109748d1000204c05341e9d
private def o6q6x98 : List Note := unpackNotes 15 584 64 28 580 69 0x1a832685f61cee2cc25280aa441c0090b28c7204d84a4686f469d8df4136129c42a50594ba2800a12e91a2005c1eb0596001250154883800a065747e010da9139adf8e0540b297450000cae8fc021a0154883801207d49f4002a909ec56a1ea1
private def o6q6x99 : List Note := unpackNotes 12 584 64 28 580 4 0x19064d0bec39dc5984a412e91a2002002fd8e826c2523437069d8df4136129c42a40a68b64000062107f800e2a855d10009809748d1000c1e75c56021a844e6b7e38150904d22c701110d0b2d95c1eb9
private def o6q6x100 : List Note := unpackNotes 11 584 64 27 580 69 0x1af54c442c39dc5984a50a68b64002402fd8e826c2523436a8933c54136129c42a033ba72000400ef000072204f930009485345b200061e75c56021a599129de86c4a02ad31e1eb9
private def o6q6x101 : List Note := unpackNotes 10 584 93 27 580 69 0x45ea988870cec5324a50a68b640a070b7c0258141b0d4a0e9c42096053145406774e40400ef0018f9f4f6824a14d16c801d9524c00000061a9814c5a800000a9dd
private def o6q6x102 : List Note := unpackNotes 10 584 93 27 579 69 0x8bd53110e19d8a6494a14d16c8142d6d5e04b028361a539fdeec12c0a628a80cee9c80801de00176905504829a2d9002250af8000000c346b6ac1000000a9dd
private def o6q6x103 : List Note := unpackNotes 10 584 93 27 579 68 0xd737912fc33b14c92a819dd391216b6af0258141b0dd47bb35412c0a628a80d5240c046b5670103bf630480cee9c802250af8000000c346b6ac1000000a9dd
private def o6q6x104 : List Note := unpackNotes 10 584 93 27 579 69 0x8b9bc897e19d8a6494a06774e41439da2b04b028361a544a002012c0a628a80d5240c046b56700d20c2f0480cee9c803614430000000c344f1b1dc00000a9dd
private def o6q6x105 : List Note := unpackNotes 9 584 93 27 580 69 0x11737912fc33b14c92940cee9c828cc19490960506c34a7326c7425814c51501aa481808d6ace0042849209019dd39094686f1c00000a5e9
private def o6q6x106 : List Note := unpackNotes 9 584 93 27 579 68 0x35b3a36e70cec5324aa06a920648cc19490960506c36553c5fa84b0298a2a182273d0048ceb0011f04b012035490304686f1c00000a5e9
private def o6q6x107 : List Note := unpackNotes 9 584 93 27 579 68 0x35b3a36e70cec5324aa048ceb0489f411b0960506c35553c5fa84b0298a2a12876e101530410025c277c12024675803b50e6400000a5e9
private def o6q6x108 : List Note := unpackNotes 8 584 93 27 580 68 0x35606bdff0cec5324aa250edc2489f411b0960506c3666b9bfa10960531464146b86202d751681212876e103b50e6400000a5e9
private def o6q6x109 : List Note := unpackNotes 8 584 93 27 579 68 0x4ac0d7bfe19d8a6495428d70c490b9678612c0a0d86aafc4cf9096053146407d66da00cfbc64120a35c3102aad90400000a5e9
private def o6q6x110 : List Note := unpackNotes 6 584 93 27 580 68 0x35606bdff0cec5324aa146b86229920cdf0960506c3471bcf7425814c51901f59b68d0fc426c00000a5f5
private def o6q6x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c43a004c3c452f5
private def o6q6x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad311
private def o6q6x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad311
private def o6q6x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad311
private def o6q6x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad311
private def o6q6x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad311
private def o6q6x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad311
private def o6q6x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad311
private def o6q6x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad311
private def o6q6x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad311
private def o6q6x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad311
private def o6q6x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad311
private def o6q6x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad311
private def o6q6x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad311
private def o6q6x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad311
private def o6q6x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d1d
private def o6q6x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d1d
private def o6q6x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d1d
private def o6q6x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d1d
private def o6q6x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a68e
private def o6q6x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2a2
def plan6q6 : List Round := [(10,o6q6x0),(61,o6q6x1),(119,o6q6x2),(348,o6q6x3),(543,o6q6x4),(1166,o6q6x5),(2947,o6q6x6),(3848,o6q6x7),(7809,o6q6x8),(11774,o6q6x9),(14245,o6q6x10),(20332,o6q6x11),(32877,o6q6x12),(50489,o6q6x13),(57691,o6q6x14),(83963,o6q6x15),(105882,o6q6x16),(118326,o6q6x17),(162292,o6q6x18),(197743,o6q6x19),(261426,o6q6x20),(368872,o6q6x21),(433585,o6q6x22),(468962,o6q6x23),(546165,o6q6x24),(588159,o6q6x25),(679364,o6q6x26),(1083936,o6q6x27),(1227083,o6q6x28),(1467814,o6q6x29),(1555421,o6q6x30),(2053685,o6q6x31),(2166190,o6q6x32),(2531555,o6q6x33),(2941299,o6q6x34),(3240818,o6q6x35),(3732271,o6q6x36),(4277607,o6q6x37),(4472013,o6q6x38),(5545264,o6q6x39),(5781200,o6q6x40),(6275577,o6q6x41),(6534330,o6q6x42),(8258831,o6q6x43),(10304056,o6q6x44),(11063491,o6q6x45),(11458577,o6q6x46),(12280398,o6q6x47),(13595036,o6q6x48),(14055844,o6q6x49),(16538025,o6q6x50),(18176960,o6q6x51),(19934794,o6q6x52),(21817143,o6q6x53),(22473252,o6q6x54),(24530581,o6q6x55),(25978498,o6q6x56),(26726033,o6q6x57),(30708545,o6q6x58),(37011975,o6q6x59),(38978966,o6q6x60),(39991354,o6q6x61),(42075163,o6q6x62),(50015053,o6q6x63),(53741324,o6q6x64),(60409697,o6q6x65),(61814515,o6q6x66),(64697512,o6q6x67),(69209634,o6q6x68),(75588028,o6q6x69),(80653661,o6q6x70),(85969737,o6q6x71),(89656928,o6q6x72),(95408521,o6q6x73),(103502487,o6q6x74),(107737340,o6q6x75),(116595554,o6q6x76),(128423603,o6q6x77),(130893217,o6q6x78),(143779788,o6q6x79),(146467188,o6q6x80),(154755766,o6q6x81),(160473625,o6q6x82),(169345680,o6q6x83),(181741270,o6q6x84),(188188231,o6q6x85),(191475284,o6q6x86),(198178383,o6q6x87),(219346552,o6q6x88),(234371394,o6q6x89),(242166869,o6q6x90),(258339575,o6q6x91),(266723142,o6q6x92),(279679019,o6q6x93),(307000902,o6q6x94),(311742141,o6q6x95),(356925699,o6q6x96),(373025107,o6q6x97),(401060175,o6q6x98),(418622279,o6q6x99),(436754938,o6q6x100),(442928057,o6q6x101),(461840496,o6q6x102),(494699149,o6q6x103),(515237580,o6q6x104),(536408990,o6q6x105),(543609010,o6q6x106),(565644440,o6q6x107),(588343089,o6q6x108),(603850478,o6q6x109),(611718133,o6q6x110),(660550758,o6q6x111),(703429984,o6q6x112),(712250315,o6q6x113),(730139562,o6q6x114),(757602647,o6q6x115),(785833279,o6q6x116),(795416501,o6q6x117),(854769496,o6q6x118),(875272801,o6q6x119),(906716613,o6q6x120),(949950439,o6q6x121),(1006145595,o6q6x122),(1052867449,o6q6x123),(1113536148,o6q6x124),(1163928766,o6q6x125),(1202831123,o6q6x126),(1242700611,o6q6x127),(1269825410,o6q6x128),(1325404700,o6q6x129),(1368271485,o6q6x130),(1397421386,o6q6x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q6x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q6x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q6x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q6x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q6x4 : List Note := unpackNotes 44 582 72 72 584 582 0x5a033f5268040045e0200200200213e06284140c010010010011ccdabb8800bc06000503000000000e429001780003000281800000089646408024a039410042694179
private def o71q6x5 : List Note := unpackNotes 44 584 73 73 584 582 0xa406bf6531008008008bc040040040040040042bc2c4030047356935680005e00000300280c00001c88e710000bc00280c00000180001d09248a4240584812034c7f21585
private def o71q6x6 : List Note := unpackNotes 44 584 74 75 584 582 0xa405c1f1a42af0b1006008bc04004004004004004004004004735654d690000bc0000000000181c84195a0001780000002806000005464368c80120480435743da9
private def o71q6x7 : List Note := unpackNotes 44 584 75 76 584 579 0x292f28484020020060040042bc2c4014018020020020020020021566f6e440001401800000000000030009f9690000000000000002803003207e2b46400900500612010cc88a9dd
private def o71q6x8 : List Note := unpackNotes 44 585 76 77 584 582 0x520295b965088040040045e0215e162003004004004004004004735648b4a50000180bc00001400c0000000721b39c880001400c0bc00300000000002103dc5a4592800c25002400a00609245649a2a305
private def o71q6x9 : List Note := unpackNotes 44 585 76 77 584 582 0xa405c3fc4a35008008008bc040040040040042bc2c4006008008e6ad29f2d20001780000180000000e447b4a50000bc00001400c00006000003218f9c88009002801824b044d7e1a56b59
private def o71q6x10 : List Note := unpackNotes 44 585 77 78 584 582 0x16d7a23712114ac40050018022f010010010010010010010010010011cd59c26e29001780000000000c0005001800e449fa5a4005e0000002800c0000000060111110cc94a110024005001824029b284c8381
private def o71q6x11 : List Note := unpackNotes 44 585 77 79 584 579 0x130d7871148040042bc2c4002800c010010010010010010010010ab221f1250001400600000000000030000037fdc5200000000000000140060001800888f74b4844009000a00304805301c55c3b5
private def o71q6x12 : List Note := unpackNotes 44 585 78 79 584 579 0x53bfcf0a29008008578588005000c010010010010010010010010ab30bec3a800000014003000000000c000010fb44940005000c00000000000000180088db738a42200480900a6f4aa883e9
private def o71q6x13 : List Note := unpackNotes 44 586 78 80 584 582 0x5a02794fe5883a0100117d780018b10005000c010010010010010010010011cd593b9cf12002f0000140030000000000000ce4308ec3a8000301780000a0018000000000111d10b344841d002402401d8d1d89a611
private def o71q6x14 : List Note := unpackNotes 44 586 79 80 584 582 0x1680a2a7c559044020022f010010010af0003162000a000c010010010010011cd59e4dbcb50000032f00001400180000000003913afa7890017800006000000000074300661d4592800184a004804922b82aace263d
private def o71q6x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001909c5d3c480090092c0005000644d61b9b2fe691
private def o71q6x16 : List Note := unpackNotes 44 586 79 81 584 582 0xb6bcfe7ffd142958800140018022f010010010010010010010010010011cd59935f276800bc00000000000c0000a000c00722299c55d0017800000000a000c000000018044447886f2d4110000a000c0900900a6cb1bcdf6b9
private def o71q6x17 : List Note := unpackNotes 44 586 80 81 584 579 0x28e338e390a40200215e162000500030040040040040040040040042acfe66fe920000a00060000000000000c00001930d93b4000000000000000a000600006002244eb455d0440090090000a000614edc56c0b6ed
private def o71q6x18 : List Note := unpackNotes 44 586 80 82 584 579 0x130c2f0c4429008008578588000a00060080080080080080080080085591c4f1c7a00000000a00060000000003000003f8fbfa4800014000c00000000000000030011191ed93b41100240240298d347d60721
private def o71q6x19 : List Note := unpackNotes 44 586 81 82 584 579 0x13b69ddb5a148040042bc2c400050001802002002002002002002002156617fb0c5400000001400060000000003000004709a38f40000000140006000000000000c00447ed33fa282200480480535ec8d69b755
private def o71q6x20 : List Note := unpackNotes 44 586 81 82 584 582 0x29014e8be74720c8040042bc5f62000180200200200200200200200239ab3b66ddb6200017800050001800000000039185d6c315000000c05e000140006000000000054848dcb471c8420048048033bc42f66c779
private def o71q6x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c000030000000003218546618a8059280003094068cca5a999fa7ad
private def o71q6x22 : List Note := unpackNotes 44 586 82 83 584 582 0x1480a091b8248431008008008bc040040040040040042bc2c4000180239ab3768eddb080005e00000000c000028000600000e44e84d3a3d0000bc0001400030000000000c0000e848ed3f3b6c409016120001400030240698debb9cabe7f9
private def o71q6x23 : List Note := unpackNotes 44 587 83 83 584 579 0x1467468cea418abc2c400028000300400400400400400400400400400018010ab4121682494000000000000c00000000500006006ecdcddb08000000000000140001800006000004939cb2747a0240090000a0000c048063cc6d60c52c2d
private def o71q6x24 : List Note := unpackNotes 44 587 83 84 584 582 0x5202520d6a41d410abc2c40000c0117808008008008008008008008008e6ac8ce5d19d680000028000302f0000000000000301c8823ed049280005e0000000000000a0000c054646ebccddb08190024000140001809008621fc6a96ec51
private def o71q6x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad0000005000060000000000000324116e824940c8012009008663e17871ac85
private def o71q6x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e000030000000000008929199d919d4825002401200ad5b76c8baccad
private def o71q6x27 : List Note := unpackNotes 44 587 84 84 584 582 0x2901516c7516d10040040045e0200200200215e162000030040040047356660ee6612200017800000600000a00006000000039161639617880005e000000140000c000018000000645200e520f20480002800018090164a0000604a88aecd0ada580ce1
private def o71q6x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce661220000000000050000300000300000000b09fcb0bc409004804a0000304a158663eeedbad15
private def o71q6x29 : List Note := unpackNotes 44 587 85 85 584 582 0x16809b90acdc8620b4020022f010010010010010010010010010af000019c8b85865c2dd00178000000000030000039145a9ca2da2002f0000000000005000018000018003a1a3301f1984880d2c01200900000a00003125b4edc184f30d61
private def o71q6x30 : List Note := unpackNotes 44 587 85 85 584 582 0x2d013a6bb9d3604108042bc000065f62000050000180200200200200200200200200239ab3720f9b90d4005e00000000000000180e45c2b32e16e800bc00000000000088c94598ca2da20640090048000050000184390ab59e776d89
private def o71q6x31 : List Note := unpackNotes 45 587 85 85 584 582 0x1680a6915d348c2054020022f010010af000018b10000280000c010010010010010011cd59d35ace9b0a00000602f000014000060000000000072372059b90d4005e000018000000000008436746625c2dd01a78ce5967c064009004802bd9849c72dcdb1
private def o71q6x32 : List Note := unpackNotes 45 587 85 86 584 579 0x4a2b8f515cc815008008008008008000060040042cc2d4000050000180200200215e4d225a691940000060000000000280000c000000003a6ad9d3614000000018000000000000d4a0764dc86a03432cb2cf80c8012009006620105f544ade5
private def o71q6x33 : List Note := unpackNotes 45 587 86 86 584 579 0x25f15997c57a05402002002002002000018010010b30b5000014000030040040042bca2b8328ae7400000600000000000000500000c00002690ec9a46500000000600000000a000018000000006a431123a6c280d0cb2cb3600001819002401200ccdff1b2c664e19
private def o71q6x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c0001d09268fcc9a46501202895f113093cc14c02432cb2cd800006064068cdb028b66d24e4d
private def o71q6x35 : List Note := unpackNotes 46 587 86 86 584 582 0x520279b979e6e6a0b4020020022f010010010010010010010b70b9000006e6ccdcf23373cf40002f000000000060000028000060001c8be2972f8b040002f00000000000500000c000006001286945656515ce80d026120090144af88093cc13c00003012694b35cfbb3f54e8d
private def o71q6x36 : List Note := unpackNotes 46 587 87 86 584 582 0xb405185df230bd20840216e0000197dc80000a00000c010010010010010010010010011cd99e6e463cdce4005e000000000000000c000005000006e46e7898dcf3d00178000000000001400001800022325f1298be2c10320048024000014000018a257c4049e60a60121d84233605520eb5
private def o71q6x37 : List Note := unpackNotes 46 587 87 87 584 582 0x1480941553282aba044020020022f010b70b9000003004004004004004004736646174c8c2f680000003000000a00000d780000000000721e6e1e3cdce40002f000003000000000000001400001a10dcecb1b9e7a144af88091e60a601298c99659b000006064009004a23b0a84266467eee9
private def o71q6x38 : List Note := unpackNotes 47 587 87 87 584 581 0x129fdf653fc1408804004004004004004000018010010b70b900000a00000c010010b3282a8e50558400000018000000000a00000c0000000046170c8c2f6800000002800003000000c0000000000079b638f37390a257c4048f305300988aae4a010155a3d7cf80048000050000060243b274356d2e1af1d
private def o71q6x39 : List Note := unpackNotes 47 587 87 87 584 582 0xb404d04799a08fd0040045e0200200200200200217600000c5e800005000006008008e6dca7f7794ff09001780000000600000000001400001800e45054dca0ab0800bc000000002800003000000c0000004a230af64617b409004ae00000a00000c2895f10123cc14c0242ab928040548f5f3e1a43528a774c9b4f51
private def o71q6x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c00000301486b39ab1282ac20348f5f3e2e00900000a00000c0480512be2024798298049a53136e97d8ca8f8d
private def o71q6x41 : List Note := unpackNotes 48 587 88 87 584 582 0x29013aed763aed8a064020021762fbd00000180200200200200200200200239b73648f63649220001780000000000723411a63411fa0000000c05e0000000000002800001800b424233828a7f848095c557250080a91ebe7c02ac561321ec5612600000600a257c42485f865cc79756fb9
private def o71q6x42 : List Note := unpackNotes 50 587 88 87 584 582 0x16809eadbb1eadc501a01001178080080080085f80000318200001400000c010010010011cdd9d76af1d76c9001780000180000050000030000000000723648ce364922002f00000000c00000000128d04458d047e802895f108b65e23ea9c68642a4a20a3622901c0c0448f5f36000006018ac264449475068d216d8fed
private def o71q6x43 : List Note := unpackNotes 50 588 88 87 584 582 0x29014d8ce64d8cf2062010010011780800800800800800863864800000c011ce19eadaf1eadc90000bc000000001800000500000300000723aed3e3aed92000178000028000018000000000060000b4b22e046c924447af9f0062b0992362b097002895f108b65e21538d0c2928828a9c925849be36a982d
private def o71q6x44 : List Note := unpackNotes 50 588 88 87 584 582 0x1480b060a73060b102163864800000c0117808008008008008008008008008e70d3633393633e80005e0000000000000030391ead9f1eadc90000bc0000000001400000c00001ca720248ebb64a311480dfe00000602247af9f0062b0990c5612e00512be2116cbc42a71a18496f9e56dd95b39855
private def o71q6x45 : List Note := unpackNotes 50 588 88 88 584 582 0x168099f8b799f8bc80a8040045e0200218e00000632400001400000c010010010010010011ce198304d98305a800000300000050000035e000000000000e44d8ca64d8cfa002f000001800000000000000500000302d04f44c8f56e4845b2f1054e3432329288281124070300888f5f3600000600c561320c5612e0112da9c5bdf6d1fd889
private def o71q6x46 : List Note := unpackNotes 51 588 89 88 584 581 0x4d7312c6b98aa02a0100100100100100000300200218e19200000a00000300400400430ccfc58c67e2fa000000c0000000000140000060000000030608b18305a80000002800000c0000018000000000000073f944d8cfa116cbc41538d0c1494414e84a2b8fa8026e12d2f1ee00911ebe7c00c561320c56126000003005b81c89b157fc18bd
private def o71q6x47 : List Note := unpackNotes 51 588 89 88 584 579 0x4e6a03c73503202a0100100100100100000300200219619a00000a00000300400400431cd730fc6b98b2000000c000000000000002800000c000033f15319f8be800000000c0000000050000018000000001f294c60c16a116cbc41538cfc000006149441404a2b8fa802412d2f1ee00911ebe7c00c561320c5612e0063a78bdb3c46398f1
private def o71q6x48 : List Note := unpackNotes 51 588 89 88 584 579 0x4ff509c7fa86202a0100100100100100000300200219619a00000a00000300400400431ce6a00c73503a000000c000000000000002800000c000035cc2f1ae62c800000000c000000000000a000003000002d6c6c67e2fa116cbc41538d0c149441404a2b8fa802412d2f1e600000300911ebe7c00c561320c5612e0063c672db6ca6e9925
private def o71q6x49 : List Note := unpackNotes 52 588 89 88 584 582 0xb40507f80c83fc1a0120100117808008008008008658000018cd00000500000180200200239c73fd41b1fea1a800bc000000300000000000500000180007239a7f31cd40e800bc000000000c0000000050000018000622ce4b11ae62c862b0970138a257c4116cbc41538d0c149441484f9f4ba36378867012d2f1e600000300911ebe7c02263e28c03a09861959
private def o71q6x50 : List Note := unpackNotes 52 588 89 87 584 582 0xb4066d2b393695b40c4020022f010010010010010010010010cf00000634400002800000dce5c1fdf720ff08800bc0000000000c000000140000060001c9fea058ff50d4005e000000000000030000d4381fd473503a23d7cf80ad8ac26431584b80144af8845b2f10a9c68614944240000063e7d2e83788671139afed0bd664b5991
private def o71q6x51 : List Note := unpackNotes 52 588 90 89 584 582 0x52025557471555d440859e1a2000000c0117808008008008008008008008008e72c9b4ab626d2b880005e00000000000000300000028000006e441fde7107f8440002f000000000000a00000180007215f16e87fa86a0f9f4ba03788672b0934bc7b802423d7cf800c56132062b097000000280000060512be2045b2f102a71a1889ac2da2d6100ccd9c1
private def o71q6x52 : List Note := unpackNotes 52 588 90 89 584 582 0x52025d980f1766064044020020022f010cf0d10000006008008008008008008e72caaae762aabaa80000000302f00000000000e44da54713695c40002f000000c00000000000000140000036a20fecf883fc220512be2045b2f102a71a1958a4a20a07cfa5d01bc43380934bc7b802423d7cd80000060062b099031584b8a9ad0a48e64fe0fd9f5
private def o71q6x53 : List Note := unpackNotes 54 588 90 89 584 582 0x5a02666e7f199ba24010011780800800800800800867800000c68800001400000300400473965d98031766074005e0000000060000005000000c0000000722aab958aaaeaa00000005000000d78000000000060000003513693fc4da571062b099031584b95802895f1022d97881538d0c0a4a20a07cfa5d01bc4338c929451a267f0dc1811ebe6c000003226350a205107f8340d4105982c64fe0fd9f5
private def o71q6x54 : List Note := unpackNotes 55 588 90 88 584 582 0x5202d3062e34c18e8148040040045e020020020020020020020021ae393337398ccdd12000178000000000006000000a000001800e4bb2fe62ecc0e80005e0000000140000030000000000060392de8da8aaaeaa2528a343f86dfc00000308f5f3e5e031584c831584b800a257c4116cbc41538d0c14944141f3e97454457126944da5710110a65b9404a4513b8691df05a49
private def o71q6x55 : List Note := unpackNotes 55 588 90 88 584 582 0xb405ccaf5c732be101d008008bf6c00000c6e8000028000006008008008008008008008008e75da60c2c698321001780000000000000000672666e5b199ba2400000180bc000000000000014000003001c910c83c5d981d0a4a20a0f9f4ba5e378867094a28d0fe1b83047af9b000000c018ac26418ac25c00512be208b65e2223b9dffc22aaba880e8532dca084e75546df8475a71
private def o71q6x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d3064200000060000000000000009a10f6333744829288281f3e97406f10ce094a28d07f0dc1811ebe7c0062b099031584b8000001400000302895f1022d9789a232a3845176607404442423102a00971d404fc00000302996e50125702a90048827c3ee08a86d55e734dbc5a99
private def o71q6x57 : List Note := unpackNotes 60 588 90 89 584 582 0xa404faf5363ebd528068040040045e020021d61da000000c010010010010011cf39e7e04c79f82d000000000cbc000000000a0000018000001c8e657763995f280005e00000280000060000006000000000e46982af1a60c8400512be2045b2f12f1538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f0018ac264954a1a81199ba2404f87dc0a8b9280402ab86f10ce02423102a0090ea027e000001814cb7286909f962d79273ddac9
private def o71q6x58 : List Note := unpackNotes 60 588 90 88 584 582 0x1680c816a39205a9a06a0100117808008008008008008008778000018f1000005000000c011cf5bebd478faf552002f00000000030000005000000c000000e4f3f0063cfc16800bc0000000000a000001800000300000393995b98e657ca00c561325e62b0970000005000000c144af8822d97882a71a1829288283e7d2e81bc43384a514687f0dc192b85b5546983210532dca2e12ae055200904f87dc0a972500805437886701223102a009348572b487f8e261af9
private def o71q6x59 : List Note := unpackNotes 61 588 91 88 584 581 0x3beb7161c56e2c681abc40000140000018020020020020020020020020020000060040043ae40b4dc4816a880000000000018000000000028000003007d7a7f0faf552000000000000050000006000000c000001e7deec3cfc168031584c831584b800a257c4116cbc41538cfc000001852510507cfa5d0378867094a28d0fe1b830d7c4910e657ca0a65b9404ab8154802413e1f300000068a3f2784588b0bfef804437886701223102a00910d077c6c626581b2d
private def o71q6x60 : List Note := unpackNotes 64 588 91 89 584 581 0x3cd6e03662dc06e40d5ea000005000000600800800800800800800800800800000c00800877ab715dc56e2c880000028000003000000000003000000001205a4e240b54400000000000000180000000050000006007d7a370faf5520062b099031584b800512be2045b2f102a719f8000003052510503e7d2e80de219c129451a0fe1b830687c24879f82d02996e53a86829c972d80a3c027c3ee08fc9e1221a5b9a5d000000601ab2f468dc06f10ce24b5d64d0652271b8257262b2cd59161b61
private def o71q6x61 : List Note := unpackNotes 66 588 91 89 585 581 0xff5de1418bbc28903540400000a000000c0080040020010008004002001000800000c0040020fb5b80d18b701bd00000050000006000000000006000000002b7159c56e2c88000002800000300000000000000c0000012059be240b54400c56132062b097000a257c408b65e2054e343029288281f3e97406f10ce094a29100000061fc37060cd75cd0faf5520532dca10d053905b0147804f87dc11f93c2647cfa5d0200a4a580000034c2016b305e8d1b80de219c16bac9a0a44e370319347e2d4f8989b95
private def o71q6x62 : List Note := unpackNotes 68 588 91 89 585 579 0x83b162c5c62c58e81aa12000005000000600400200100080040020010008004000006002001081aef09cc5de146800000280000030000000000030000000016e03262dc06f40000014000001800000000000006000000adc51f15b8b22000000a000000c18ac2640c5612e00144af88116cbc40a9c686052510503e7d2e80de219c129451a0fe1b8305d61928902d5102996e5086829c82d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d75944000001852271b814da1dd943ebd5281490de219c20d1ed8a0d4f8989b9d
private def o71q6x63 : List Note := unpackNotes 71 588 91 89 585 582 0x5b0f75691d8ead24102944400000a000000c008bc02001000800400200100080040020011cc2d8b16163162c840000014000001817800000000000018000392ef098c5de1468000002800000302f0000000000000000c07202ec598b701bd094a29100000061fc37065e23d7cf800c56132062b097000a257c408b65e2054e343029288281f3e974e45fa2b515b8b2216baca2000000c29138dcbc750143014cb72843414e416c051e013e1f7047e4f081f3e974002929e02016b305e8d1b8a9f07802240b5440690c82c401a08532dca0215172500805470698de4ac000001806920d39c03adcd042dbc9
private def o71q6x64 : List Note := unpackNotes 75 588 91 89 585 581 0x17e28758fc50f102900400211b08e8000014000001801000800400200100080040021177569178ead24500000050000006000000000000000c00003162bdc62c590800000280000030000000000000000018001533062ef0a342528a4400000187f0dc1811ebe7c0062b099031584b800512be2045b2f102a71a1814944140f9f4ba056668916e037a16baca2000000c29138dc0ea028602996e5086829c82d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3706d51e08adc59154b5d6510000006080497523c750143014cb7280a8b9280402a9152dc040809d4120cbd1a370196fd20ce5d3179bfd
private def o71q6x65 : List Note := unpackNotes 78 588 91 89 585 582 0x2d00c6e7f1c8dcfe880e80200117cac00000625a000005000000600400200100080040020010008e64efc50df1f8a1ea002f0000000a000000c0000000000000019c9d5a42e3ab49140000001817800000000000392b0944c62c5908292884800000307cfa5d2f0de219c129451a0fe1b83023d7cf800c56132062b097000a257c408b65e272f063948bbc28d02016af000000617a346e5e1bc43382d759341489c6e0750143014cb72843414e416c051e013e1f7047e4f081f3e974a4e2a5f116e037a009d41a000000c2f468dc7c37886705aeb2680092ea40ea028602996e51504b8790240120827c3ee02100b59878ff42b62229750296f0af705c31
private def o71q6x66 : List Note := unpackNotes 82 588 91 89 585 582 0x5201911c21922384d00d0040020011780400213709c800000180100080040020011ccce373f7646e7f540000000032f00000140000018000000000393f1432c7e287a80005e00000280000030000003000000000727568e98ead245000000500000060512be2045b2f12f1538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f0018ac264e4eafde918b1642027c3e6000000c23f27840f9f4ba5e00a4a780805acc17a346e037886705aeb26829138dc0ea028602996e5086829c9aaff4fba2ef0a3404f87cc0000018100b5981fe856cac54b701002750482f468dc06f10ce0b5d64d00125d481d4050c0532dca2a8e04a4808443661722dc06e404410690c82c401a086f10ce02152059bcf0af705c45
private def o71q6x67 : List Note := unpackNotes 84 588 91 89 585 582 0xa4032fc16725f82da0620080040022b0080120080040020010a38524000000c008e68722383724470a200017800000000018000001ca373f5646e7f540002f00000140000018000000000018000392d2838c7e287a823d7cf800c561325e315849800000300144af88116cbc40a9c686052510503e7d2e80de219c129451a72147e078ead245075013f00000060532dca10d05392f2d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d75934e4fcb24118b16420ea027e000000c0a65b9423812925e1d129f804f87dc0402d6607fa15b02a5b808013a82417a346e037886705aeb2690876d1f7aa2ef0a24074b1fe856c3454b7010704846593c0120de219c16bac9a021101ce72fc1f8bdc65
private def o71q6x68 : List Note := unpackNotes 86 588 92 89 585 581 0xd13c28c513c2a40c54f0a88000014000000c0080040090043402006802001000001800852e5f82ae25f82e2000090012000000060000000000a0000006012238271223851000000000000014000000c0000000600001a7df862373faa08f5f3e0031584c818ac24c000000c00512be2045b2f102a71a1814944141810fca039a3510100b5980e9eafc3f143d41d4050c0532dca10d053905b01458000001809f0fb823f27841a128a2054e3430100b5982f468dc06f10ce0b5d64d06bb58e875692283a809f8000001814cb72847025240744a7e013e1f70100b5981fe856c0a96e02004ea0905e8d1b80de219c16bac9a7413b92c410c58b1d00908532dca042016b302064f0697049c05cec0121fe856c0a96e0244ab83e9165e8d1b80de219c16bac9a03a8ccb0587dbb45c99
private def o71q6x69 : List Note := unpackNotes 84 588 92 89 585 582 0x86af62e2f7162e30102556400000060043e010024010480400de6a744f097144f0ad01100000005000000302700120240068000000180e52fc14712fc1710000ac0048000000000002800000181c96d027e24470a22f2a76a07f287f0100b59979fc3706047af9f0018ac274000000c18ac25c002895f1022d97881538d0ce5b5b67111b9fd50bd1a3701bc43382d75934bca44e3300000030750143014cb72843414e416c051e013e1f7047e4f0834251440a9c6867251c50887e287a85e8d1b80de219c16bac9a5e0125d6800000183a80a180a65b94238129203a253f009f0fb80805acc0ff42b6054b701316028d743ab49142f468cc000000c0de219c16bac9a08d2d092b1d4050c0532dca02016b30064f0690901168a3678513f81fe856c0a96e022a19c46512862c58e81082064f0680834923d6e00d04124a910587dbb45c9d
private def o71q6x70 : List Note := unpackNotes 78 588 92 89 585 582 0x54400000a00000062402006d34bb171778b1718280a800000500000034604800901200379513c20c513c2b404400000014000000d5800000612002404800d0001ca0e561e25f82e208b65e2054e3432f149441424fa2b3500482016b307f0dc1811ebe7c0062b0990315849800000181cad9d27224470a21a128a2054e3432f0805acc17a346e037886705aeb26829138cc000000c1d4050c0532dca10d053905b0147804f87dce5b5b67111b9fd507fa15b02a5b8097809d4120bd1a330000003037886705aeb2680092ea40ea028602996e508e04a480e894fc027c3ee7251c50887e287a83fd0ad8152dc04bcab83e905e8d19800000181bc43382d7593411a5a120750143014cb7280805acc0193c1a0808b451d22c5b543ab491418ff42ae00000060a96e0202093ca588802410de219c04225930a5008965994d180327834242ab692b19434661cd1
private def o71q6x71 : List Note := unpackNotes 70 588 92 89 582 582 0x14000000c4800da562e2db162e305015000000a000000603e002404800000600de544f03b144f0ad0110c56132062b09300000030271b923840121538d0c254c7c3900682016b307f0dc1811ebe7ce48c758912fc17110d053905b0147804f87dcad605e31004854e3430100b5982f468dc06f10ce0b5d64d0522719800000183a80a19cadbd45a24470a232fcd320b6028f009f0fb978402d6607fa15b02a5b808013a834000000c2f468dc06f10ce0b5d64d00125d481d4050ce5ff640911b9fd502016b30064f0682022d14bcf0a27b000000307fa15b02a5b8082ae0fa417a346e037886705aeb268234b4240ea028652c0254c87e287a85994d18032783418042623e44cf43800000183fd0ad8152dc046521407d1329fd5ac06f10ce225aeb26808402d66023c041e80ca043eada2e18a1d01
private def o71q6x72 : List Note := unpackNotes 63 588 92 90 581 582 0x50000003120036923665ee2c5c60a02a08f5f3600000068c0900120240cb2ce8037929b328a289e15a0221489c6e03a809f8000001ab0532dca1215c0aa4012027c3ee1242debb401a0402d6605e8d1b806f10ce725181a544bf05c4004975203a80a19782996e5091c3c812009013e1f700805acc07fa15b0152dc04004ea0902f468cc000000c06f10ce727e8a654488e14411a5a1203a80a19782996e500805acc00c9e0d02022d140f0a27b000000303fd0ad80a96e02055c1f4817a346e01bc4339ca8ba37111b9fd50100b5980f0107a5e2d25cbc0b3299f00000030064f0681804262044cf4580ff42b602a5b80824280fa053fab5806f10ce226012a643f143d40826ea3b0168923d66000000601a080c9e0d016883855200d042a5b8080c4074cf1a2e18a1d0d
private def o71q6x73 : List Note := unpackNotes 54 588 92 25 582 581 0x1000000180659670035222d62d0b1718280a83a809f0000003014cb72015c0aa002404f87d8216f5d801b10383c08513c2b40440092ea00ea027c000000c0532dc80e1e408009013e1f634ce84440068f18fc702f468d806f10cc1eca07425f82e208d2d0803a80a100a65b9092e6e34801220cbe0c0f0a27e03fd0ad0152dc0015707d00bd1a3200000060378866142857a122385108f5d5201d4050820cbe0c0b329a20064f06030084c01133d0c000000c0ff42b4054b700090a03e029fd5a806f10cc160fbb82373faa026ea3a543c041e02037f538f166533c000000c0193c1868c021300400a16a0e1fe85680a96e00526576dab2a6991d41
private def o71q6x74 : List Note := unpackNotes 51 588 92 26 584 582 0x375eca768b7278d29025014cb74000000312086416001b4845ac5a162e30501501bc43100000034616bac98241cad6680240532dc824338084003791514078289e15a022132d6ca00de2188000001ab0b5d64c12030578801202996e4122bf1f5801a1e31f8e01fe8568054b700724b015484bf05c40a7f56a00de2199785aeb26090a9b9600090832f83016653440064f0601804260044cf4500ff42ac000000c054b700725e0ea48488e144080b33e70103788664e20cbe0c013751d00f01078006fea70166533c000000c00c9e0c030084c000142d401fe8568054b7000583eee08dcfea810d0923d6c01a0813751b0000003020f0107804241b22c9004820193c1804242af638b2a6991d45
private def o71q6x75 : List Note := unpackNotes 44 588 92 26 581 582 0x6a664ced7278d2902501bc431000000312086416001b489a487a162e30501503fd0ab00000030152dc00f808cb2700480de219848670108006f22a280f0513c2b40441133d1403fd0ab00000030152dc01383ca58800480de219848afc7d600684197c180b329a200327831c8fb75ac12fc17100050b5007fa15a0152dc0158856c5600480de21981065f06009ba8e8078083c0037f5380b3299e00000060064f062d28f55d824470a205204cbc50024100c0b4a2e14b397464111ffd008521ebc13131dc1e0000006013751d00f01078341f39040385994d100193c18749a1050c460961d69
private def o71q6x76 : List Note := unpackNotes 39 588 92 26 581 582 0xd4cc99dae4f1a5204a054b7040000006241247ad8036913490f42c5c60a02a00c9e1000000068c30084c048849ff30048152dc004820e154006f2542c2b8513c2b40443b37edc0064f080000003561804260241f97a180240a96e002434d411003420cbe0c013751d00f01078d493d8a9097e0b8829dbc1c0064f062b0c02130004cbc500240181694052ce5d0088ffe80683fc402bc3c64013751b000000301e020f08c4f86e72122385101505203bb0a802410a59cb6000000604111ffd00a4015ea50048204dd474041e020f0081e3b84c460961d69
private def o71q6x77 : List Note := unpackNotes 34 588 92 26 581 582 0x35212039b93c69481280327840000001890491eb600da46c0c8c0b1718280a809ba8d800000180f010787c3049bc80240193c18241070aa003792a1615c289e15a02215e1e32009ba8d800000180f010789c0d916480240193c182434d41100340181694052ce5d0088ffe8c481d26c097e0b88b0d33cd2009ba8e8078083c016d2020024100c9e0c0201816946c0e8ca28e84e7ba0170abe36a029672d80000018088ffe84626d170f0911c268128290534f0c01a0a41c6f04c460961d6d
private def o71q6x78 : List Note := unpackNotes 30 588 92 26 580 581 0x45212039b93c694812803278400000018083855001a912550d02c5c60a02a026ea36000000603c041e006c8b2401200c9e0c034d41100362309e4c0513c2b40441a679a4013751b000000301e020f005b48080090064f061a1e591c001a147f2e2029672e80447ff434a48ac4097e0b8820835e6c0813751d020f010780e8c09432011381d194512139ee80081081050614b396c000000c0447ff40749c58aed6841add9d
private def o71q6x79 : List Note := unpackNotes 27 588 92 26 580 582 0x35143e27b93c694812809ba8d800000189041c2a800da475e2e60b1718280a829672d80000018088ffe87c00af52802404dd4742434d41100371184f260289e15a022021020a029672d80000018088ffe87c23b414002404dd474843cb2380034101ad68c2e2ac56c401d19451525ea2c825f82e20641a889500482088ffe80642445fb00a8203c898006423f6210000003009040e8ca280882948ad6841add9d
private def o71q6x80 : List Note := unpackNotes 23 588 92 26 581 582 0xd450f89ee4f1a5204a0447ff80000006240a69e1803691d78b982c5c60a02a03a328600000068c273dd0048634f630048111ffd04833f30a006e264350f0513c2b404471bdb82200e8ca180000019709cf74000d444a8024088ffe85421d7ac0034101ad68c1e1d5826400f22600d49d11a5025f82e201a0c416d9c300000030250407913000820a3ccd6841add9d
private def o71q6x81 : List Note := unpackNotes 19 588 92 25 581 582 0x1af49187b93c69481281d19430000003120a69e18036960d998058b8c140543ab04b800000180791300f847ec4600903a328a1219f9850036564350f0513c2b4044111cedf41c756097000000300f226001268550024b07465143443af5800682917d5a00024112493cc062c22050e980319dd1
private def o71q6x82 : List Note := unpackNotes 18 588 92 25 580 69 0x117a48c3dc9e34a4094a0e8ca180000018a19f985003529d4fc90b1718280a947560970000003140f22600a1268550024a0e8ca28510ebd6001ad4e14480513c2b404400c5a801d5825c000000c03c898006919f000903a328a2435aef801509249e60c22050e980319dd1
private def o71q6x83 : List Note := unpackNotes 17 588 92 25 580 70 0xd7a48c3dc9e34a4094503c8988000000c480f6ec800d853a9f92162e305015144924f10000003363dc657048e7aa92009140f22600905dcec801a6cce771c0513c2b4054249278800000183dc657019063ec01203c8980035aef80150468ab40297a5ce980319dd1
private def o71q6x84 : List Note := unpackNotes 14 588 92 25 580 70 0x3590dbbb7278d29025144924f100000031203dbb200369721e42058b8c1405471fadc4c000000c28468ab42e0dc6fa8024512493cc241773b2006a3348fed2144f0a90190468ab400bd1a700484924f31a679732e980319de9
private def o71q6x85 : List Note := unpackNotes 11 588 92 25 580 69 0x6b21b776e4f1a5204a508d1570000000c9192cba401b9721e42058b8c1405409266280000018379bc10f34fa9ac012508d156848a9ed3600d2ed81ca10513c2a409521e723ee980319ded
private def o71q6x86 : List Note := unpackNotes 10 588 92 25 580 69 0x22c86dddb93c6948129423455c00000031454f69b006a5b8bcba162e305015024998a00000060de6f040cc42e1d0049423455a01c21fa00352e1ede4fdcf3c1e11
private def o71q6x87 : List Note := unpackNotes 9 588 64 25 580 69 0x22c86ddd8e67c6ca0129423455c01143843f40000d2a5704540b8bc70402a0493314041bcde08000dbce340002411a2ad00128cf7483fb9f3e0e1d
private def o71q6x88 : List Note := unpackNotes 9 588 64 25 579 68 0x6ab69332399f1b2804aa09266280a43843f40000d96e48ea017178e08054352e108081cd2b000000b0b5800048124cc70008cf7483fb9f3e0e1d
private def o71q6x89 : List Note := unpackNotes 8 588 64 25 580 68 0x355b49991ccf8d9402550e6958805209d71980006ab7247500b8bc70402a079a7e404909d71980006839a5600004105203fb9f3e0e1d
private def o71q6x90 : List Note := unpackNotes 7 588 92 25 580 68 0x1a819d1eb93c694812a83cd3f20000006504eb8cc01b33f2c90a162e3010190275c6600d03cd3f60410520fdcf3c1e1d
private def o71q6x91 : List Note := unpackNotes 5 64 64 25 580 68 0x4a06747a399f1b2824a0f34fc808128bd1ac4000c60235d017178e0031a0eecf03fb9f3e00e96
private def o71q6x92 : List Note := unpackNotes 4 588 64 25 580 68 0x25033a3d1ccf8d940255518ae4004418209c0003538f7a6444ffd6e0e45
private def o71q6x93 : List Note := unpackNotes 4 588 64 25 579 68 0xd2dfd624733e36500947d736e0088304138000698f7a6444ffd6e0e45
private def o71q6x94 : List Note := unpackNotes 4 588 64 25 579 67 0x52dfd624733e36500947d736e008486aa28000691a478244ffd6e0e45
private def o71q6x95 : List Note := unpackNotes 4 588 64 25 579 68 0xd066dca8733e3650094149d14008486aa28000691a478244ffd6e0e45
private def o71q6x96 : List Note := unpackNotes 4 588 64 24 579 67 0x50cdb950e67c6ca0128527450021ac289400034f47c6244ffd6e0e45
private def o71q6x97 : List Note := unpackNotes 4 588 64 23 579 67 0x519b72a1ccf8d94025149d14008721dac0001a50636644ffd6e0e45
private def o71q6x98 : List Note := unpackNotes 4 588 64 23 579 68 0xd6d82581ccf8d94025154882808721dac0001a50636644ffd6e0e45
private def o71q6x99 : List Note := unpackNotes 3 64 349 23 580 68 0x96d8258393c694892473ee8020a0c6cd13fd6c10ea2
private def o71q6x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b0722
private def o71q6x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b0722
private def o71q6x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f973c
private def o71q6x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
private def o71q6x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973c
def plan71q6 : List Round := [(10,o71q6x0),(61,o71q6x1),(119,o71q6x2),(348,o71q6x3),(543,o71q6x4),(1166,o71q6x5),(2947,o71q6x6),(3848,o71q6x7),(7809,o71q6x8),(11774,o71q6x9),(14245,o71q6x10),(20332,o71q6x11),(32877,o71q6x12),(50489,o71q6x13),(57691,o71q6x14),(83963,o71q6x15),(105882,o71q6x16),(118326,o71q6x17),(162292,o71q6x18),(197743,o71q6x19),(261426,o71q6x20),(368872,o71q6x21),(433585,o71q6x22),(468962,o71q6x23),(546165,o71q6x24),(588159,o71q6x25),(679364,o71q6x26),(1083936,o71q6x27),(1227083,o71q6x28),(1467814,o71q6x29),(1555421,o71q6x30),(2053685,o71q6x31),(2166190,o71q6x32),(2531555,o71q6x33),(2941299,o71q6x34),(3240818,o71q6x35),(3732271,o71q6x36),(4277607,o71q6x37),(4472013,o71q6x38),(5545264,o71q6x39),(5781200,o71q6x40),(6275577,o71q6x41),(6534330,o71q6x42),(8258831,o71q6x43),(10304056,o71q6x44),(11063491,o71q6x45),(11458577,o71q6x46),(12280398,o71q6x47),(13595036,o71q6x48),(14055844,o71q6x49),(16538025,o71q6x50),(18176960,o71q6x51),(19934794,o71q6x52),(21817143,o71q6x53),(22473252,o71q6x54),(24530581,o71q6x55),(25978498,o71q6x56),(26726033,o71q6x57),(30708545,o71q6x58),(37011975,o71q6x59),(38978966,o71q6x60),(39991354,o71q6x61),(42075163,o71q6x62),(50015053,o71q6x63),(53741324,o71q6x64),(60409697,o71q6x65),(61814515,o71q6x66),(64697512,o71q6x67),(69209634,o71q6x68),(75588028,o71q6x69),(80653661,o71q6x70),(85969737,o71q6x71),(89656928,o71q6x72),(95408521,o71q6x73),(103502487,o71q6x74),(107737340,o71q6x75),(116595554,o71q6x76),(128423603,o71q6x77),(130893217,o71q6x78),(143779788,o71q6x79),(146467188,o71q6x80),(154755766,o71q6x81),(160473625,o71q6x82),(169345680,o71q6x83),(181741270,o71q6x84),(188188231,o71q6x85),(191475284,o71q6x86),(198178383,o71q6x87),(219346552,o71q6x88),(234371394,o71q6x89),(242166869,o71q6x90),(258339575,o71q6x91),(266723142,o71q6x92),(279679019,o71q6x93),(307000902,o71q6x94),(311742141,o71q6x95),(356925699,o71q6x96),(373025107,o71q6x97),(401060175,o71q6x98),(418622279,o71q6x99),(436754938,o71q6x100),(442928057,o71q6x101),(461840496,o71q6x102),(494699149,o71q6x103),(515237580,o71q6x104),(536408990,o71q6x105),(543609010,o71q6x106),(565644440,o71q6x107),(588343089,o71q6x108),(603850478,o71q6x109),(611718133,o71q6x110),(660550758,o71q6x111),(703429984,o71q6x112),(712250315,o71q6x113),(730139562,o71q6x114),(757602647,o71q6x115),(785833279,o71q6x116),(795416501,o71q6x117),(854769496,o71q6x118),(875272801,o71q6x119),(906716613,o71q6x120),(949950439,o71q6x121),(1006145595,o71q6x122),(1052867449,o71q6x123),(1113536148,o71q6x124),(1163928766,o71q6x125),(1202831123,o71q6x126),(1242700611,o71q6x127),(1269825410,o71q6x128),(1325404700,o71q6x129),(1368271485,o71q6x130),(1397421386,o71q6x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q6 : Segment.Describes 6 13 1330644130 1417710524 3 (result 6 13 plan6q6).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q6 : Segment.Describes 71 13 1330644130 1417710524 3 (result 71 13 plan71q6).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value6 : ones 6697415 (unionWord (result 6 13 plan6q6).2 (result 71 13 plan71q6).2)=6666680 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual6 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+6))+87))).card=6666680 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=6) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q6 good71q6 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value6
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q7x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q7x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q7x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e59450430504120848a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o6q7x3 : List Note := unpackNotes 36 582 70 71 583 582 0x80113eb0625b42862408680801002004739c9d2002b04800050c000000544590201818050c080200802008020080200802ca2ea08281
private def o6q7x4 : List Note := unpackNotes 42 582 71 72 584 582 0x40043e0212010480819bec7abf154009c06240506241a00001c8a400560900c000a0c00000054b264080603005060401004010040100401004015085d410281
private def o6q7x5 : List Note := unpackNotes 44 582 72 73 584 582 0x8b69d27530800f824048066fa23b8aa004e0900a06241a00c0001c89252002b04800180140c00000064951902008060180080200802008020080200ac20ba820281
private def o6q7x6 : List Note := unpackNotes 44 582 72 74 579 582 0x2d107530800f824048050337d006e2a80138240140c48340006001c88529001582400006000000325546408020180600200802008020080200802e14175040281
private def o6q7x7 : List Note := unpackNotes 44 582 72 75 579 581 0x903ba9840002400050336a072e2a8000480140cd0031a00000145290009003120000140c00000049ba8c82010080281820100804020100804060061274175080281
private def o6q7x8 : List Note := unpackNotes 44 582 72 76 579 582 0x5a54c2003e090120050337d07cb8aa004e0900140c4800c68000072369290015800c4800002818000000c9234640802018060020080200802008020080295d05d4100281
private def o6q7x9 : List Note := unpackNotes 44 582 72 76 579 582 0xb4183530800f8240480140cdf463ae2a801382400503120031a00001c91f4a4005609000018000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q7x10 : List Note := unpackNotes 44 582 72 77 579 582 0x1685cb530800f82404800a066fa218b8aa004e09000a06241a00006001c928252002b0480001800140c00000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q7x11 : List Note := unpackNotes 44 582 72 77 579 581 0x243f9a98400024000140cda91eae2a80004800503340031a000003814a400006241200000503000000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q7x12 : List Note := unpackNotes 44 582 72 78 579 581 0x2445ed4c20001200066d46deb8aa00003009000503341a0000021f25200120900000140c00000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q7x13 : List Note := unpackNotes 44 582 72 78 579 582 0x5a3606a61001f0480018480050337d216ae2a80000c9c12000a06241a00001c984d2900000cac12000002818000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q7x14 : List Note := unpackNotes 44 582 72 79 579 582 0x16883cd4c2003e090001848002819be8c02b8aa004e09006241a00001c93b094800ac12000300000503000000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q7x15 : List Note := unpackNotes 44 582 72 79 579 582 0x5a2f93530800f824048002819be938ab8aa004e0900028189068000c0001c9e4694800ac120000180005030000001945451902008060180080200802008020080200b27282ea0800281
private def o6q7x16 : List Note := unpackNotes 44 582 72 79 579 582 0x5a4dbb530800f824048002819be9e20b8aa004e0900028189068000c0001ca29a94800ac120000180005030000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q7x17 : List Note := unpackNotes 44 582 72 80 579 581 0x123c09a9840002400002819b52274b8aa000120002819a00031a000003264948000018904800000281800000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q7x18 : List Note := unpackNotes 44 582 72 80 579 581 0x2489635308000480019b53240b8aa00000c024000503341a000003f8e94800482400000140c0000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q7x19 : List Note := unpackNotes 44 582 72 80 579 581 0x93222d4c200000c02400002819b53f6ab8aa000120002819a0d000000018470a94800482400000140c00000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q7x20 : List Note := unpackNotes 44 582 72 81 579 582 0x168fd3b530800f8000624048000a066fa46e6b8aa004e0001890000a06241a00001c985da52002b0000c4800000140c00000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q7x21 : List Note := unpackNotes 44 582 72 81 579 582 0x1691b23530800f824048066fa6152b8aa004e090000a062400031a00001c9db1252002b048000018000140c000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q7x22 : List Note := unpackNotes 44 582 72 82 579 582 0xb46134d4c2003e09012000140cdf4769eb8aa004e090000503120d000001800724e854a400560900000180000a06000000326ed2464080201806002008020080200802008028247417504000281
private def o6q7x23 : List Note := unpackNotes 44 582 72 82 579 581 0x48ed05a9840002400000a066d49ce4b8aa000120000a066800031a00000376725200120000c48000000a060000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q7x24 : List Note := unpackNotes 44 582 72 82 579 582 0xb49cc8d4c2003e09012000140cdf4dd76b8aa004e090000503120000c6800007282404a400560000c48000000a06000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q7x25 : List Note := unpackNotes 44 582 72 82 579 581 0x24dd5ad4c20001200066d5045cb8aa0000001890000503341a000004670a5200120000c48000000a0600000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q7x26 : List Note := unpackNotes 44 582 72 82 579 582 0x16a087da984007c120240337d4667ae2a8013824000140c4800031a00001ca905129000000cac120000002818000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q7x27 : List Note := unpackNotes 44 582 72 83 579 582 0x5a46603530800f8240480002819be94802b8aa004e09000028189000031a00001c9616494800ac120000018000050300000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q7x28 : List Note := unpackNotes 44 582 72 83 579 581 0x24a3f36a6100009000336a58502e2a800048000140cd000031a00000330692900090000312000000140c0000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q7x29 : List Note := unpackNotes 44 582 72 83 579 582 0x5a5848b530800f8240480002819be9980eb8aa004e09000028189000031a00001ca8b569480000032b048000000503000000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q7x30 : List Note := unpackNotes 44 582 72 83 579 582 0x5a65fcb530800f8240480002819bea8b30b8aa004e09006241a00001cae15c94800ac1200003000000503000000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q7x31 : List Note := unpackNotes 44 582 72 84 579 582 0x169458a6a61001f0480900cdf4b84e2e2a8013824000050312000031a00001c9b9044a400560900000c000000a060000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q7x32 : List Note := unpackNotes 44 582 72 84 579 581 0x92e11ad4c20001200066d4dc792e2a80004803341a000003a6ae94800000189048000000281800000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q7x33 : List Note := unpackNotes 44 582 72 84 579 581 0x9371c6d4c20001200001800002819b53a68ab8aa000000c0240000503341a000004d21c948004824000000140c000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q7x34 : List Note := unpackNotes 44 582 72 84 579 582 0x5a74cd9a984007c1200001848000140cdf5347eae2a8000003270480000a06241a00001ca8add4a4000000cac120000000a060000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q7x35 : List Note := unpackNotes 44 582 72 84 579 582 0x5a9a3b9a984007c120240337d51596b8aa004e090000140c480000c68000072be299290015824000001800002818000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q7x36 : List Note := unpackNotes 44 582 72 85 579 582 0x169455e3530800f8240480000a066fa5f126b8aa004e0900000a06241a00000c0001c9b9e2a52002b04800000180000140c00000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q7x37 : List Note := unpackNotes 44 582 72 85 579 582 0x1697c42b530800f8240480000a066fa6e764b8aa004e0900000a06241a0000006001c9e6e2a52002b04800000180000140c00000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q7x38 : List Note := unpackNotes 44 582 72 85 579 581 0x24dce91a9840002400000140cda9e6d92e2a800048000050334000031a00000461714a400240000312000000050300000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q7x39 : List Note := unpackNotes 44 582 72 85 579 582 0x169e6d23530800f8240480000a066fa8c2bcb8aa004e0900000a0624000031a00001ca82a725200000032b048000000140c000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q7x40 : List Note := unpackNotes 44 582 72 85 579 582 0x16a30a83530800f8240480000a066faa0a76b8aa004e0900000a0624000031a00001ca9fdc252002b04800000180000140c00000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q7x41 : List Note := unpackNotes 44 582 72 85 579 582 0x16a8296b530800f8240480000a066faa7f4ab8aa004e0900000a06241a0000006001cb411b252002b0480000c00000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q7x42 : List Note := unpackNotes 44 582 72 85 579 582 0x16a9fcbb530800f8240480000a066fad0446b8aa004e0900000a06241a0000006001cb648da52002b04800000180000140c00000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q7x43 : List Note := unpackNotes 44 582 72 86 579 582 0x169a0859a98400000c03e090120000140cdf4d9210b8aa004e0900000503120d00000018007275da84a40056090000001800000a06000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q7x44 : List Note := unpackNotes 44 582 72 86 579 582 0x65a6c8fb6a6100000300f824048000050337d3aecaae2a80138240000140c48340000006001c9eada129001582400006000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q7x45 : List Note := unpackNotes 44 582 72 86 579 582 0x2d3aec3b530800f824048000050337d3d5aaae2a80138240000140c48340000006001ca6c6592900158240000006000002818000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q7x46 : List Note := unpackNotes 44 582 72 86 579 581 0x49ead1da98400024000000a066d536306b8aa0001200000a0668000031a0000060c11a520000001890480000000a06000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q7x47 : List Note := unpackNotes 44 582 72 86 579 581 0x25362ead4c20001200066d583022b8aa000000300900000503341a0000067e2a2520012090000000140c0000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q7x48 : List Note := unpackNotes 44 582 72 86 579 581 0x960c0135308000000c024000000a066d59f884b8aa0001200000a06683400000000186b9862520012090000000140c0000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q7x49 : List Note := unpackNotes 44 582 72 87 579 582 0x19699f86ad4c200000018f82404800002819be9ae5f4b8aa00000019382400000a06241a00001c9cd3fa94800000032b0480000000503000000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q7x50 : List Note := unpackNotes 44 582 72 87 579 582 0x1969ae5d8d4c2003e0900000184800002819be9cd3d6b8aa004e09006241a00001c9fea0694800ac1200000300000005030000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q7x51 : List Note := unpackNotes 44 582 72 87 579 582 0x5a734ee3530800f82404800002819be9fe9e0b8aa004e09000002818906800000c0001ca0fef494800ac120000001800000503000000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q7x52 : List Note := unpackNotes 44 582 72 87 579 582 0x5a7fa713530800f82404800002819bea0feceb8aa004e0900000281890680000006001ca6d2a694800ac12000030000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q7x53 : List Note := unpackNotes 44 582 72 87 579 582 0x5a83facb530800f82404800002819bea6d280b8aa004e0900000281890680000006001caaab9694800ac120000001800000503000000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q7x54 : List Note := unpackNotes 44 582 72 87 579 582 0x16a6d266d4c200000300f82404800002819beaaab70b8aa004e0900000281890680000006001caecbfa94800ac12000000180000050300000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q7x55 : List Note := unpackNotes 44 582 72 87 579 582 0x5aaaad53530800f82404800002819beaecbd4b8aa004e09000002818906800000c0001cb3373294800ac1200000018000005030000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q7x56 : List Note := unpackNotes 44 582 72 87 579 581 0x95d9771a9840002400000050336accdc32e2a8000480000140cd0000031a000006982fd290000000624120000000140c0000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q7x57 : List Note := unpackNotes 44 582 72 87 579 582 0x5accdbc3530800f82404800002819beb4c158b8aa004e0900000281890000031a00001cb995de94800ac00000c4800000005030000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q7x58 : List Note := unpackNotes 45 582 90 90 584 582 0x135b2c0a0ecb028366cb4ef748d1cb0298aa800f824048000005000000cdf43995b880000e2a8013824000001400000312000000c680000721e7e014000029001582400000006000000280000060000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q7x59 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9a3c9d1c72c0a62aa00012000000019b50f3ef7a000038aa00012000000a0000019a000000c68000003ebd408000052000000018904800000000a000001800000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q7x60 : List Note := unpackNotes 45 582 90 90 579 581 0x4b028332c0a0d9a3bc392f2c0a62aa00012000000019b50faf472000038aa000000030090000005000000cd06800000481694800005200120900000000140000030000000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q7x61 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb0283668ed4d0dcb0298aa80000000c0240000000a0000019b512059c2000038aa00012000000a0000019a0d00000000006056e2b4800005200120900000000140000030000000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q7x62 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b3471f9dce5814c554000240000000a0000019b515b8a3a000038aa00012000000a0000019a0d0000000000605b80ca800005200120900000000140000030000000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q7x63 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9b29aa4f3396053155000000018f824048000005000000cdf45b80a680000e2a80000000c9c12000000a000001890680000722ef099400002900000000cac1200000000280000060000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q7x64 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb0283668d08983cb0298aa80000000c0240000000a0000019b5177843a000038aa000000030090000005000000cd0680000062c57c8000052000000018904800000000a000001800000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q7x65 : List Note := unpackNotes 45 582 90 90 579 582 0xc252c0a0ecb028366ca67148de5814c554007c12000000612000001400000337d18b1562000038aa004e090000001890680000723ab487400002900000000cac1200000000280000060000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q7x66 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b365325134f2c0a62aa003e09012000001400000337d1d5a3a2000038aa004e090000005000000c480000031a00001c8fc50cd00000a4005609000000018000000a0000018000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q7x67 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd94b6a141cb0298aa800f824048000005000000cdf47e284080000e2a80138240000014000003120d000000018007246e7eb400002900158240000000018000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q7x68 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b3456f0f4e5814c554000240000000a0000019b52373ec2000038aa00012000000a0000019a000000c6800000911c1480000520012000000c4800000000a0000018000000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q7x69 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b365278e9e72c0a62aa003e09012000001400000337d2446fba000038aa004e090000005000000c480000031a00001c92fc14d00000a40056000000c4800000000a0000018000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q7x70 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd949aee3bcb0298aa800f824048000005000000cdf497e08080000e2a8013824000001400000312000000c68000072513c214000029001582400000006000000280000060000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q7x71 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b365250a6a72c0a62aa003e09012000001400000337d289e072000038aa004e090000005000000c483400000006001c962e2dd00000a4005609000000018000000a0000018000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q7x72 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd9489920dcb0298aa800f824048000005000000cdf4b1714880000e2a80138240000014000003120d00000030000725eaad74000029001582400000006000000280000060000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q7x73 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b343d4c70e5814c554000240000000a0000019b52f55622000038aa00012000000a0000019a000000c6800000c9d0708000052000000018904800000000a00000180000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q7x74 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3651bad2872c0a62aa003e09012000001400000337d327412a000038aa004e09000000189068000072693c26400002900000000cac1200000000280000060000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q7x75 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b365188e77f2c0a62aa003e09012000001400000337d349e09a000038aa004e090000005000000c480000031a00001c9bff19100000a4005609000000018000000a0000018000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q7x76 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd94599203cb0298aa800f824048000005000000cdf4dff8a280000e2a80138240000014000003120d0000003000072797c794000029001582400000006000000280000060000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q7x77 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b365130461f2c0a62aa003e09012000001400000337d3cbe332000038aa004e090000005000000c483400000006001c9f9d3dd00000a4005609000000018000000a0000018000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q7x78 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b341c88aee5814c554000240000000a0000019b53f3a722000038aa00012000000a0000019a000000c680000111b56080000520012000000c4800000000a000001800000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q7x79 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3650bc81872c0a62aa003e09012000001400000337d446d4ea000038aa004e090000005000000c480000031a00001ca5af32900000a40056000000c4800000000a0000018000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q7x80 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd941a54efcb0298aa800f824048000005000000cdf52d796e80000e2a8013824000001400000312000000c6800007299a2dc4000029001582400000006000000280000060000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q7x81 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b365005bd132c0a62aa003e09012000001400000337d4cd164a000038aa004e090000005000000c483400000006001caa30c1d00000a4005609000000018000000a0000018000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q7x82 : List Note := unpackNotes 45 582 90 90 579 581 0x960507658141b34039db465814c554000240000000a0000019b554617a2000038aa00012000000a0000019a000000c680000157d51480000520012000000c4800000000a000001800000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q7x83 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cd94257bbecb0298aa800f824048000005000000cdf557d4ee80000e2a8013824000001400000312000000c68000072b5a519400002900000000cac1200000000280000060000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q7x84 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3650af2b132c0a62aa003e09012000001400000337d5ad2832000038aa004e090000005000000c480000031a00001caf16cd100000a4005609000000018000000a0000018000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q7x85 : List Note := unpackNotes 44 582 90 90 580 582 0x94b0283b2c0a0d9b287e7fc596053155001f04809000000a0000019beaf16c8500001c5500270480000028000006241a0000006000183a252729650cc40000290015824000000060000002800000600000129b73d154571f7200000c8100c0000018077dc6200000181077dc56020080200982db8501305b70602008025db8d84065fca86500000175
private def o6q7x86 : List Note := unpackNotes 44 582 90 90 579 581 0x4b0283b2c0a0d9a132b0632c0a62aa0001200000005000000cdab1b140d00001c55000090000005000000cd000000634000094db9e84571f5200001480000000624120000000028000006182db85060b6e0c0005db8d841fca85100000641008b42f99021a34a7c00000304e4e43c81340b09e043a668d8100a092d4902824b51c080402b00ff9408c2baa900000175
private def o6q7x87 : List Note := unpackNotes 43 582 90 90 580 581 0x960507658141b3430bfee65814c554000240000000336ad551a740000715400000006012000000a0000019a60b6e1468c16dc18000bb71b083f95082000014801685f3224b07aea891a0584f01d3346c0000005000000c4125a9210496a38001601ff2878bbeca00000c82092663c09a0584f0234d756c00000305462b8e81290e3a604b5a0d781079a7ee059e3aea81355458e046a5c23810e695820666b687500000179
private def o6q7x88 : List Note := unpackNotes 38 582 90 91 580 582 0x124b0283b2c0a0d9b287e9922cb0298aa800f8240480000019be9b9c5ae80000e2a8013800000189000000280000062485495b468681613c03a668d8010496a49c98922b0800005206a5c2380734ac12b1cc1a1912024998f0340b09e034d756c0000030a315c740a438e9816b41af0079a7ee0cf1d75446606350c800003248324b4362c000003241d04eb8ce3410d35d5f019450b8ea24116b41af0103cd3f701200443100000179
private def o6q7x89 : List Note := unpackNotes 33 582 90 91 581 582 0x492c0a0ecb028366ca236ee0b2c0a62aa010496a48f90496a38901200000066fa78ce69a000038aa03cd3f70678ebaa4e4feb61e240e6958a000001891a780891a1a0584f01a6babe0a315c742f75d949298087ab800005201e69fb833c75d51b194f54b12e839a5608b8d02c278c8fae6dc80000060467685944ceeb2dfc069aeaf889462b8e80c595a572800002b082917a358a3410d35d5f01492b8be90000017d
private def o6q7x90 : List Note := unpackNotes 30 583 90 26 581 582 0x492c0a0e960506c6ca4d2317a5814c52a0d35d5e0a315c70f959d9c10901e69fb090bd1ac80000018df54dd6b600000e2541a6babc1462b8e271cf3c561203cd3f2000001891a780881a149a93809dadb181f5cdb414fa71c0a8dd339b00000a40d35d5e0a315c7008726b4909040f34fd808a4d49c01052745000000181056f944021a193ec2c9dadb1868fae6da018b90757800000ced
private def o6q7x91 : List Note := unpackNotes 30 583 93 28 583 581 0x23de941ddbf0cec5329401e69fb018a977012c0a0d8d05be8d084b0298a54069aeaf01462b8e00e79e2b090079a7ec034f0118000000636a2267a8a00000389501a6babc0518ae3801c9ad242401e69f900000019a0f98b640d01a193ec04ed6d8c03eb9b680a7d38e008028eb700000052081a6babc08518ae380813280a424201e69fb0206864fb020293a28000000182240d54cf024213b5b63020fae6da02155ff26000000ced
private def o6q7x92 : List Note := unpackNotes 25 583 64 28 580 582 0x3534649eac39dc598941462b8e001202601e609b0948d1b285be8d0826c25388a81f5cdb4000a7d38e000f8e95597c004828c571c0024121aa86023791133d451c1503eb9b680014fa71c002319811be80090518ae4004481ac289400680d0c9f60000a4e89800889502610000c80a178f8a09041f5cdb4000641ac28940068321bb8d240024191060825011a080a4e898000c876283b0671
private def o6q7x93 : List Note := unpackNotes 22 584 93 28 581 582 0x1a957e041c33b14c9281f5cdb41202601e612c0a0d86ca28c94aa12c0a628a8052744c04a813083e35a11ab0481f5cdb412090d543000000186d23436bf200000388a8052744c04a813082e2e4dec90481f5cdb8000000300d6144a0d44210af341602a91070d0c12e680082f5f650000005212080a4e898040d6144a0d06214408a8000001589
private def o6q7x94 : List Note := unpackNotes 19 584 93 28 581 581 0x452afc08386762992503eb9b68026cd3204b028361a10bb0e409605314540293a260254098402e4dec90481f5cdb400d6144600000030d88c76834800000e22a0149d130912a04c20315f89d48240fae6dc0000001820390ed6068406d7ec604055220e04304b9a006223b63d0000003da1
private def o6q7x95 : List Note := unpackNotes 19 584 93 28 579 70 0x6a218ce370cec5324a280a4e898241366990258141b0d94679b35425814c51514055220e0a1825cd01f109990a82450149d130481ac288c00000061ac910c62d000000e22a015488380c12e6800f6b37a8240293a28000000180390ed60682ed7d7801652e8a025d234400980a68000003da1
private def o6q7x96 : List Note := unpackNotes 19 584 93 28 579 69 0x4510c671b867629925280a4e89828303ffa04b028361a518b87450960531454a02a91070a1825cd00a1ed66f50494052744c140721db000000030d88e7bfee000000e22a015488380c12e6800a4a6fc8240293a2800000018065747c068100e9f401652e8a025d234400980a68000003da1
private def o6q7x97 : List Note := unpackNotes 17 584 64 28 580 581 0x8a218ce35873b8b30940293a260002ca31c81361291a1a1397ac704d84a710a8055220e0006097340000a4a6fc80048052744c000195d1f8043623729a123815080aa441c0019065747c000d080a4e8a004190156ad40011082ca5d1400109748d1000204c05341ea1
private def o6q7x98 : List Note := unpackNotes 15 584 64 28 580 69 0x1a832685f61cee2cc25280aa441c0090b28c7204d84a4686f469d8df4136129c42a50594ba2800a12e91a2005c1eb0596001250154883800a065747e010da9139adf8e0540b297450000cae8f8001a0154882809207d49f4002a909ec56a1ea5
private def o6q7x99 : List Note := unpackNotes 12 584 64 28 580 4 0x19064d0bec39dc5984a412e91a2002002fd8e826c2523437069d8df4136129c42a40a68b64000062107f800e2a855d10009809748d1000c1e75c56021a844e6b7e38150904d22c900110d0b2d95e1cbd
private def o6q7x100 : List Note := unpackNotes 11 584 64 27 580 69 0x1af54c442c39dc5984a50a68b64002402fd8e826c2523436a8933c54136129c42a033ba72000400ef000072204f930009485345b200061e75c56021a599129de4704a02ad3201cbd
private def o6q7x101 : List Note := unpackNotes 10 584 93 27 580 69 0x45ea988870cec5324a50a68b640a070b7c0258141b0d4a0e9c42096053145406774e40400ef0018f9f4f6824a14d16c801d9524c00000061a9814c5a800000a9e1
private def o6q7x102 : List Note := unpackNotes 10 584 93 27 579 69 0x8bd53110e19d8a6494a14d16c8142d6d5e04b028361a539fdeec12c0a628a80cee9c80801de00176905504829a2d9002250af8000000c346b6ac1000000a9e1
private def o6q7x103 : List Note := unpackNotes 10 584 93 27 579 68 0xd737912fc33b14c92a819dd391216b6af0258141b0dd47bb35412c0a628a80d5240c046b5670103bf630480cee9c802250af8000000c346b6ac1000000a9e1
private def o6q7x104 : List Note := unpackNotes 10 584 93 27 579 69 0x8b9bc897e19d8a6494a06774e41439da2b04b028361a544a002012c0a628a80d5240c046b56700d20c2f0480cee9c803614430000000c344f1b1dc00000a9e1
private def o6q7x105 : List Note := unpackNotes 9 584 93 27 580 69 0x11737912fc33b14c92940cee9c828cc19490960506c34a7326c7425814c51501aa481808d6ace0042849209019dd39094686f1c00000a5ed
private def o6q7x106 : List Note := unpackNotes 9 584 93 27 579 68 0x35b3a36e70cec5324aa06a920648cc19490960506c36553c5fa84b0298a2a182273d0048ceb0011f04b012035490304686f1c00000a5ed
private def o6q7x107 : List Note := unpackNotes 9 584 93 27 579 68 0x35b3a36e70cec5324aa048ceb0489f411b0960506c35553c5fa84b0298a2a12876e101530410025c277c12024675803b50e6400000a5ed
private def o6q7x108 : List Note := unpackNotes 8 584 93 27 580 68 0x35606bdff0cec5324aa250edc2489f411b0960506c3666b9bfa10960531464146b86202d751681212876e103b50e6400000a5ed
private def o6q7x109 : List Note := unpackNotes 8 584 93 27 579 68 0x4ac0d7bfe19d8a6495428d70c490b9678612c0a0d86aafc4cf9096053146407d66da00cfbc64120a35c3102aad90400000a5ed
private def o6q7x110 : List Note := unpackNotes 6 584 93 27 580 68 0x35606bdff0cec5324aa146b86229920cdf0960506c3471bcf7425814c51901f59b68d0fc426c00000a5f9
private def o6q7x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c43a004c3c452f9
private def o6q7x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad315
private def o6q7x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad315
private def o6q7x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad315
private def o6q7x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad315
private def o6q7x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad315
private def o6q7x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad315
private def o6q7x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad315
private def o6q7x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad315
private def o6q7x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad315
private def o6q7x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad315
private def o6q7x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad315
private def o6q7x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad315
private def o6q7x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad315
private def o6q7x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad315
private def o6q7x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d21
private def o6q7x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d21
private def o6q7x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d21
private def o6q7x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d21
private def o6q7x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a690
private def o6q7x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2a4
def plan6q7 : List Round := [(10,o6q7x0),(61,o6q7x1),(119,o6q7x2),(348,o6q7x3),(543,o6q7x4),(1166,o6q7x5),(2947,o6q7x6),(3848,o6q7x7),(7809,o6q7x8),(11774,o6q7x9),(14245,o6q7x10),(20332,o6q7x11),(32877,o6q7x12),(50489,o6q7x13),(57691,o6q7x14),(83963,o6q7x15),(105882,o6q7x16),(118326,o6q7x17),(162292,o6q7x18),(197743,o6q7x19),(261426,o6q7x20),(368872,o6q7x21),(433585,o6q7x22),(468962,o6q7x23),(546165,o6q7x24),(588159,o6q7x25),(679364,o6q7x26),(1083936,o6q7x27),(1227083,o6q7x28),(1467814,o6q7x29),(1555421,o6q7x30),(2053685,o6q7x31),(2166190,o6q7x32),(2531555,o6q7x33),(2941299,o6q7x34),(3240818,o6q7x35),(3732271,o6q7x36),(4277607,o6q7x37),(4472013,o6q7x38),(5545264,o6q7x39),(5781200,o6q7x40),(6275577,o6q7x41),(6534330,o6q7x42),(8258831,o6q7x43),(10304056,o6q7x44),(11063491,o6q7x45),(11458577,o6q7x46),(12280398,o6q7x47),(13595036,o6q7x48),(14055844,o6q7x49),(16538025,o6q7x50),(18176960,o6q7x51),(19934794,o6q7x52),(21817143,o6q7x53),(22473252,o6q7x54),(24530581,o6q7x55),(25978498,o6q7x56),(26726033,o6q7x57),(30708545,o6q7x58),(37011975,o6q7x59),(38978966,o6q7x60),(39991354,o6q7x61),(42075163,o6q7x62),(50015053,o6q7x63),(53741324,o6q7x64),(60409697,o6q7x65),(61814515,o6q7x66),(64697512,o6q7x67),(69209634,o6q7x68),(75588028,o6q7x69),(80653661,o6q7x70),(85969737,o6q7x71),(89656928,o6q7x72),(95408521,o6q7x73),(103502487,o6q7x74),(107737340,o6q7x75),(116595554,o6q7x76),(128423603,o6q7x77),(130893217,o6q7x78),(143779788,o6q7x79),(146467188,o6q7x80),(154755766,o6q7x81),(160473625,o6q7x82),(169345680,o6q7x83),(181741270,o6q7x84),(188188231,o6q7x85),(191475284,o6q7x86),(198178383,o6q7x87),(219346552,o6q7x88),(234371394,o6q7x89),(242166869,o6q7x90),(258339575,o6q7x91),(266723142,o6q7x92),(279679019,o6q7x93),(307000902,o6q7x94),(311742141,o6q7x95),(356925699,o6q7x96),(373025107,o6q7x97),(401060175,o6q7x98),(418622279,o6q7x99),(436754938,o6q7x100),(442928057,o6q7x101),(461840496,o6q7x102),(494699149,o6q7x103),(515237580,o6q7x104),(536408990,o6q7x105),(543609010,o6q7x106),(565644440,o6q7x107),(588343089,o6q7x108),(603850478,o6q7x109),(611718133,o6q7x110),(660550758,o6q7x111),(703429984,o6q7x112),(712250315,o6q7x113),(730139562,o6q7x114),(757602647,o6q7x115),(785833279,o6q7x116),(795416501,o6q7x117),(854769496,o6q7x118),(875272801,o6q7x119),(906716613,o6q7x120),(949950439,o6q7x121),(1006145595,o6q7x122),(1052867449,o6q7x123),(1113536148,o6q7x124),(1163928766,o6q7x125),(1202831123,o6q7x126),(1242700611,o6q7x127),(1269825410,o6q7x128),(1325404700,o6q7x129),(1368271485,o6q7x130),(1397421386,o6q7x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q7x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q7x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q7x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q7x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q7x4 : List Note := unpackNotes 44 582 72 72 584 582 0xb4067ea4d008008bc0400400400427c0c508281802002002002399b5771001780c000a06000000001c852002f00006000503000000112c8c812501ca080212120a94175
private def o71q7x5 : List Note := unpackNotes 44 584 73 73 584 582 0x2901afd94c4020020022f010010010010010010af0b100c011cd5a4d5a00017800000c00a030000072239c40002f000a03000000600006449148009024b044d7f21589
private def o71q7x6 : List Note := unpackNotes 44 584 74 75 584 582 0x1480b83e34855e16200c0117808008008008008008008008008e6aca9ad2000178000000000030390832b40002f0000000500c00000a8a8031c45400a0181204804b5743dad
private def o71q7x7 : List Note := unpackNotes 44 584 75 76 584 579 0x292f28484020020060040042bc2c4014018020020020020020021566f6e440001401800000000000030009f9690000000000000002803002a07e2b45400902400500612cc88a9e1
private def o71q7x8 : List Note := unpackNotes 44 585 76 77 584 582 0x1480a56e59422010010011780857858800c010010010010010011cd5922d2940000602f00000500300000001c86ce7220000500302f000c000000000054941f62d225002400a00609005649a2a305
private def o71q7x9 : List Note := unpackNotes 44 585 76 77 584 582 0x5202e1fe251a8040040045e0200200200200215e162003004004735694f9690000bc00000c00000007223da5280005e00000a0060000300000190c7ce44090028018240592800c254457e2256b39
private def o71q7x10 : List Note := unpackNotes 44 585 77 78 584 582 0x5b5e88dc48452b10014006008bc040040040040040040040040040047356709b8a4005e00000000003000140060039127e96900178000000a003000000001807434433252834b0048090005001892db284c8385
private def o71q7x11 : List Note := unpackNotes 44 585 77 79 584 579 0x130d7871148040042bc2c4002800c010010010010010010010010ab221f1250001400600000000000030000037fdc5200000000000000140060001800688f74b4834009012000500185b01c55c3b9
private def o71q7x12 : List Note := unpackNotes 44 585 78 79 584 579 0x53bfcf0a29008008578588005000c010010010010010010010010ab30bec3a800000014003000000000c000010fb44940005000c00000000000000180068db738a41a00480900b6f4aa883ed
private def o71q7x13 : List Note := unpackNotes 44 586 78 80 584 582 0x5a02794fe5883a0100117d780018b10005000c010010010010010010010011cd593b9cf12002f0000140030000000000000ce4308ec3a8000301780000a0018000000000111910b344841900240240218d1d89a615
private def o71q7x14 : List Note := unpackNotes 44 586 79 80 584 582 0x1680a2a7c559044020022f010010010af0003162000a000c010010010010011cd59e4dbcb50000032f00001400180000000003913afa789001780000600000000004494600cc3884a004804802b82aace263d
private def o71q7x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001909c5d3c481201202c94000c2544561ba32fe671
private def o71q7x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e000000002800300000000601d0d1e21bcb5034b00480014001812024b6cb1bcdf6bd
private def o71q7x17 : List Note := unpackNotes 44 586 80 81 584 579 0x51c671c72148040042bc2c4000a0006008008008008008008008008559fccdfd2400014000c0000000000001800003261b27680000000000000014000c0000c003489d68aba068012012016edc66c0a6f1
private def o71q7x18 : List Note := unpackNotes 44 586 80 82 584 579 0x130c2f0c4429008008578588000a00060080080080080080080080085591c4f1c7a00000000a00060000000003000003f8fbfa4800014000c0000000000000003000d191ed93b40d002402402d8d347d60725
private def o71q7x19 : List Note := unpackNotes 44 586 81 82 584 579 0x13b69ddb5a148040042bc2c400050001802002002002002002002002156617fb0c5400000001400060000000003000004709a38f40000000140006000000000000c00347ed33fa281a004804805b5ec8d69b759
private def o71q7x20 : List Note := unpackNotes 44 586 81 82 584 582 0x29014e8be74720c8040042bc5f62000180200200200200200200200239ab3b66ddb6200017800050001800000000039185d6c315000000c05e000140006000000000054748dcb471c83a004804803bbc42f66c77d
private def o71q7x21 : List Note := unpackNotes 44 586 82 83 584 582 0x5a026ed4dbb5d034020022f010010010010af000062c4000280006008008008008e6ac9d11a747a002f0000300000a00018000000000390ed873b6c4005e0000050000c000030000000003a18546618a8b250000612801201248aca5a999fa7a9
private def o71q7x22 : List Note := unpackNotes 44 586 82 83 584 582 0x1480a091b8248431008008008bc040040040040040042bc2c4000180239ab3768eddb080005e00000000c000028000600000e44e84d3a3d0000bc0001400030000000000c0000c8769f9db620024024b000050000c89adebb9cabe7fd
private def o71q7x23 : List Note := unpackNotes 44 587 83 83 584 579 0xa33a3467520c55e1620001400018020020020020020020020020020000c00855a090b4124a000000000000600000000280003003766e6ed840000000000000a0000c00003000004e72c9d1e8009004800014000186bcc6d60c52c31
private def o71q7x24 : List Note := unpackNotes 44 587 83 84 584 582 0x5202520d6a41d410abc2c40000c0117808008008008008008008008008e6ac8ce5d19d680000028000302f0000000000000301c8823ed049280005e0000000000000a0000c054546ebccddb08150024012000028000309621fc6a96ec55
private def o71q7x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad00000050000600000000000002a4116e824940a8012009009663e17871ac89
private def o71q7x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e000030000000000008909199d919d4821002401200cd5b76c8baccb1
private def o71q7x27 : List Note := unpackNotes 44 587 84 84 584 582 0x2901516c7516d10040040045e0200200200215e162000030040040047356660ee6612200017800000600000a00006000000039161639617880005e000000140000c0000180000007424a401ca41e40480000a000062c940000c094068aecd0ada580ce1
private def o71q7x28 : List Note := unpackNotes 44 587 84 85 584 579 0x25c2d35c2dd004004004004004004004004004000060040042bc0516b7516d10000000000300000000050000300000660ce66122000000000005000030000030000000091613f961788090094000060940158663eeedbad15
private def o71q7x29 : List Note := unpackNotes 44 587 85 85 584 582 0x16809b90acdc8620b4020022f010010010010010010010010010af000019c8b85865c2dd00178000000000030000039145a9ca2da2002f00000000000050000180000180032123301f198488090161200901a634edc584f2ed65
private def o71q7x30 : List Note := unpackNotes 44 587 85 85 584 582 0x2d013a6bb9d3604108042bc000065f62000050000180200200200200200200200200239ab3720f9b90d4005e00000000000000180e45c2b32e16e800bc00000000000088a94598ca2da2054009004804b90ab99e774d8d
private def o71q7x31 : List Note := unpackNotes 45 587 85 85 584 582 0x1680a6915d348c2054020022f010010af000018b10000280000c010010010010010011cd59d35ace9b0a00000602f000014000060000000000072372059b90d4005e000018000000000008426746625c2dd01278ce5967c0640090048033d9849c72dcdb5
private def o71q7x32 : List Note := unpackNotes 45 587 85 86 584 579 0x4a2b8f515cc815008008008008008000060040042cc2d4000050000180200200215e4d225a691940000060000000000280000c000000003a6ad9d361400000001800000000000094a0764dc86a02432cb2cf80c8012009007620105f544ade9
private def o71q7x33 : List Note := unpackNotes 45 587 86 86 584 579 0x25f15997c57a05402002002002002000018010010b30b5000014000030040040042bca2b8328ae7400000600000000000000500000c00002690ec9a46500000000600000000a000018000000004a431123a6c28090cb2cb3600001819002401200ecdff1b2c664e1d
private def o71q7x34 : List Note := unpackNotes 46 587 86 86 584 582 0x16809b9e5e6e79c809008008bc040040040040042cc0000316a00002800006008008008e6bcbe2a72f8b04005e0000006000000000028000060001c8a2b7328ae74005e0000000018000000028000060000e89a3f326919402895f113093cc14c02432cb2cd800006064068edb028b66d24e51
private def o71q7x35 : List Note := unpackNotes 46 587 86 86 584 582 0x29013cdcbcf373505a01001001178080080080080080080085b85c80000373666e7919b9e7a00017800000000030000014000030000e45f14b97c582000178000000000028000060000030009424a2b2b28ae74048130900480a257c4049e60a6012696b35d03b3f52e91
private def o71q7x36 : List Note := unpackNotes 46 587 87 86 584 582 0x5a028c2ef9185e9042010b700000cbee400005000006008008008008008008008008008e6ccf37231e6e72002f000000000000000600000280000372373c4c6e79e800bc000000000000a00000c00011152f894c5f160815002401202895f5000006049e60a60122184233605520eb9
private def o71q7x37 : List Note := unpackNotes 46 587 87 87 584 582 0x1480941553282aba044020020022f010b70b9000003004004004004004004736646174c8c2f680000003000000a00000d780000000000721e6e1e3cdce40002f000003000000000000001400001a51ac7251b9e7a048f30530094c64cb2cf80c80000140000181200901a3b0a84266467eee9
private def o71q7x38 : List Note := unpackNotes 47 587 87 87 584 581 0x4a7f7d94ff05022010010010010010010000060040042dc2e4000028000030040042cca0aa3941561000000060000000002800003000000001185c3230bda00000000a00000c0000030000000000032be523cdce4091e60a60135155c940202af47af9f000900480000140000183b274356d2e1af1d
private def o71q7x39 : List Note := unpackNotes 47 587 87 87 584 582 0x2d013411e66823f401001178080080080080080085d80000317a0000140000180200239b729fdde53fc24005e000000018000000000050000060039141537282ac2002f000000000a00000c000003000000128491857b230bda0240b944afa800003024798298048557250080a91ebe7c01a43528a774c9b4f51
private def o71q7x40 : List Note := unpackNotes 47 587 87 87 584 582 0x52026c921cd9246829008008008bc040040040040040040040042ec723411ce6823f40002f0000000000018000005000006003914fedf29fe12000178000000000000a00000c00000301284b39ab1282ac20248f5f3e017090048000014000018512be202479829804a25b136e97d8ca8f91
private def o71q7x41 : List Note := unpackNotes 48 587 88 87 584 582 0x520275daec75db140c8040042ec5f7a000003004004004004004004004004736e6c91ec6c92440002f00000000000e468234c6823f4000000180bc000000000000500000300168233828a7f8497155c940202a47af9f00ab1584c87b1584b80000050000030a257c42495f865cc79756fbd
private def o71q7x42 : List Note := unpackNotes 50 587 88 87 584 582 0x16809eadbb1eadc501a01001178080080080085f80000318200001400000c010010010011cdd9d76af1d76c9001780000180000050000030000000000723648ce364922002f00000000c00000000148d04458d047e8512be2116cbc47d538d0c854944146c452038180891ebe7c0000028000018c5613218ac25c34978a8b4d216d8fed
private def o71q7x43 : List Note := unpackNotes 50 588 88 87 584 582 0xa4053633993633c8188040040045e0200200200200200218e19200000300473867ab6bc7ab7240002f0000000006000001400000c00001c8ebb4f8ebb6480005e00000a0000060000000000180002d1b241f1b249100c5613218ac25c8c0512be2116cbc42a71a18525105022901c0c022a96b65f4dbe36a9821
private def o71q7x44 : List Note := unpackNotes 50 588 88 87 584 582 0x1480b060a73060b102163864800000c0117808008008008008008008008008e70d3633393633e80005e0000000000000030391ead9f1eadc90000bc0000000001400000c00001c88aa39451d76c90118d1ebe6c00000c031584c862b097002895f108b65e21538d0c2928828496a79469d95b39855
private def o71q7x45 : List Note := unpackNotes 50 588 88 88 584 582 0xb404cfc5bccfc5e4054020022f010010c700000319200000a000006008008008008008008e70cc1826cc182d40000018000002800001af0000000000007226c65326c67d0017800000c00000000000000280000181693e6e247ab7242a71a182928829188920381804447af9f00000050000030c561320c5612e002895f1112d812fcdf6d1fd889
private def o71q7x46 : List Note := unpackNotes 51 588 89 88 584 582 0x9ae6258d731540540200200200200200000600400431c3240000140000060080080086199f8b18cfc5f4000001800000000002800000c0000000060c1163060b500000005000001800000300000000000023c16a89b19f42a71a182928829084a2b8fa8025b096978f700488f5f3e0062b099062b097000000500000182895f105b309cbb157fc18bd
private def o71q7x47 : List Note := unpackNotes 51 588 89 88 584 579 0x4e6a03c73503202a0100100100100100000300200219619a00000a00000300400400431cd730fc6b98b2000000c000000000000002800000c000033f15319f8be800000000c000000005000001800000000f7a27460c16a1538d0c149442400000604a2b8fa802412d2f1ee00911ebe7c00c561320c5612e002895f1063565ffb3c46398f1
private def o71q7x48 : List Note := unpackNotes 51 588 89 88 584 579 0x4ff509c7fa86202a0100100100100100000300200219619a00000a00000300400400431ce6a00c73503a000000c000000000000002800000c000035cc2f1ae62c800000000c000000000000a00000300000e95f5467e2fa1538d0c149441404a2b8fa802412d2f1e600000300911ebe7c00c561320c5612e002895f10637546fb6ca6e9925
private def o71q7x49 : List Note := unpackNotes 52 588 89 88 584 582 0xb40507f80c83fc1a0120100117808008008008008658000018cd00000500000180200200239c73fd41b1fea1a800bc000000300000000000500000180007239a7f31cd40e800bc000000000c00000000500000180006235cbe71ae62c80144af893916cbc41538d0c149441494f9f4ba3e378867012d2f1e600000300911ebe7c00c5613222631d2ad3a09861959
private def o71q7x50 : List Note := unpackNotes 52 588 89 88 584 582 0xb40536959c9b4ada0620100117808008008008008008008008678000018d1000005000001b9cb41fdf720ff08800bc00000000006000000050000018000723fd40b1fea1a800bc000000000000060001a8e69eac73503a00c561325662b09700144af8822d97882a71a1829288283e7d30800000c1bc4338096978f7004a26b82defbd664b598d
private def o71q7x51 : List Note := unpackNotes 52 588 90 88 584 582 0x29015557471555d440859e1a2000000c0117808008008008008008008008008e72d36956c4da5710000bc00000000000000c00000140000037241fde7107f8440002f00000000000140000030000e551ba721fea1a8378867012d2f1ee009ac8f5f3e0062b099062b09700144afa8000006116cbc41538d0c149441444d6e45ec6100ccd9c1
private def o71q7x52 : List Note := unpackNotes 52 588 90 89 584 582 0x52025d980f1766064044020020022f010cf0d10000006008008008008008008e72caaae762aabaa80000000302f00000000000e44da54713695c40002f000000c00000000000000140000036a0cb3d7883fc2208b65e2054e3430292882958f9f4ba03788670126978f7004847af9f000000280000060c56132062b09700a9ad0a48e64fe0fd9f5
private def o71q7x53 : List Note := unpackNotes 54 588 90 89 584 582 0x2d0133373f8ccdd12008008bc0400400400400400433c00000634400000a00000180200239cb2ecc018bb303a002f000000003000000280000060000000391555cac555755000000028000006bc000000000030000001a82a173226d2b8831584b80ac2895f1022d97881538d0c0a4a20a07cfa5d01bc4338e929451a2e7f0dc1811ebe7c000000a000001912da85102883fc1a06208485982c64fe0fd9f9
private def o71q7x54 : List Note := unpackNotes 55 588 90 88 584 582 0x5202d3062e34c18e8148040040045e020020020020020020020021ae393337398ccdd12000178000000000006000000a000001800e4bb2fe62ecc0e80005e000000014000003000000000006039783a208aaaeaa3f86e0c11ebe6c00000302f31584c831584b800a257c4116cbc41538d0c14944141f3e9740de219c54364f48344da57100d0a65b9404b4513b8691df05a4d
private def o71q7x55 : List Note := unpackNotes 55 588 90 89 584 582 0x2d013995eb8e657c203a0100117ed800000c6e800001400000300400400400400400400400473ae69830b1a60c84005e00000000000000000ce4666e5b199ba24000000c05e000000000000005000000c0072070f7a8bb303a0f9f4ba03788672f2528a341fc3706047af9f000000280000060c56132062b097000a257c408b65e2054e343111991f1928aaaea20320a65b94128e75546df8475a75
private def o71q7x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d3064200000060000000000000000a911233374483e7d2e80de219c129451a0fe1b83023d7cf800c56132062b097000a257d4000003045b2f102a71a19a1b7f1b89176607403442423102a00971d4050c0532dd20000018125702a90048827c3ee08c86d55e734dbc5a9d
private def o71q7x57 : List Note := unpackNotes 60 588 90 89 584 582 0x29013ebd4d8faf54a01a010010011780800875876800000300400400400400473ce79f8131e7e0b40000000032f00000000028000006000000723995dd8e657ca00017800000a0000018000001800000000391a60abc69832102895f1022d97881538d0cbc52510503e7d2e80de219c129451a0fe1b83023d7cf800c56132062b09729663a484666e890545c94020155c3788670121188150048750143014cb7480000060495c0aa401248e89d58379273ddac5
private def o71q7x58 : List Note := unpackNotes 60 588 90 89 584 582 0x2d014816a39205a9a06a010011780800800800800800800877800000c78800001400000300473d67d7a8f1f5eaa4005e000000000300000028000006000000723cfc018f3f05a002f000000000014000003000000300000391ccadcc732be5062b099031584b97802895f5000000c116cbc40a9c686052510503e7d2e80de219c129451a0fe1b83023d7cf92aa567b234c1908125702a9004ae09f0fb81517250080541bc43380908c40a80243a80a18690b46b997f8e261af9
private def o71q7x59 : List Note := unpackNotes 61 588 91 89 584 581 0x77ab7161c56e2c681abc400000a000000c010010010010010010010010010000018010010eb48169b8902d5100000000000018000000000014000001801f5e9fc3ebd5480000000000000a000000c000000c000000f3ef761e7e0b418ac2640c5612e00144af88116cbc40a9c686052510900000060f9f4ba037886704a514683f86e0c08f5f3e1490b150e657ca0495c0aa401204f87dca91f93ca000000cf1130bfef80441bc43380908c40a80243a80a18218af868c626581b2d
private def o71q7x60 : List Note := unpackNotes 64 588 91 89 584 582 0xf35b80d98b701b90357a80000140000018020020020020020020020020020000030020021deadc57715b8b22000000a000000c00000000000c000000004816938902d5100000000000000060000000014000001801f5e8dc3ebd54831584c818ac25c002895f1022d97881538d0c0a4a212000000c1f3e97406f10ce094a28d07f0dc1811ebe7c2847d9a1e7e0b50a1a0a72365b0147804f87dc11f93c22a1a5b9a5d000000601a797a346e03788670d2d759341ca44e3703a80a1825ace354cd59161b61
private def o71q7x61 : List Note := unpackNotes 66 588 91 89 585 581 0xff5de1418bbc28903540400000a000000c0080040020010008004002001000800000c0040020fb5b80d18b701bd00000050000006000000000006000000002b7159c56e2c88000002800000300000000000000c0000012059be240b54418ac2640c5612e00144af88116cbc40a9c686052510503e7d2e80de219c129451a0fe1b7f000000608f5f3e13ebc510faf55221a0a720b6028f009f0fb823f2784e8f9f4ba0401494f2e100b5780000030bd1a3701bc43382d759341489c6e0750143031cdc884d4f8989b95
private def o71q7x62 : List Note := unpackNotes 68 588 91 89 585 579 0x83b162c5c62c58e81aa12000005000000600400200100080040020010008004000006002001081aef09cc5de146800000280000030000000000030000000016e03262dc06f40000014000001800000000000006000000adc51f15b8b220c5613a000000c18ac25c002895f1022d97881538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f09604d48902d5110d053905b0147804f87dc11f93c207cfa5d000a4a780805acc17a346e037886705aeb26829138cc00000183a80a1812f75e2a43ebd5281290de219c2111ed8a0d4f8989ba1
private def o71q7x63 : List Note := unpackNotes 71 588 91 89 585 582 0x2d87bab48ec756920814a2200000500000060045e01000800400200100080040020010008e616c58b0b18b1642000000a000000c0bc0000000000000c0001c97784c62ef0a3400000140000018178000000000000000603923b27645b80de87f0dbf8000003047af9f2f00c56132062b097000a257c408b65e2054e343029288281f3e97406f10ce72a680b48adc5910a44e3300000060ea02865e14cb72843414e416c051e013e1f7047e4f081f3e974002929e02016b305e8d1b80de219c641b72e5191205aa201a08532dca0215172500805470698de4ac000001806837886700d55846edcd042dbc9
private def o71q7x64 : List Note := unpackNotes 75 588 91 89 585 581 0x17e28758fc50f102900400211b08e8000014000001801000800400200100080040021177569178ead24500000050000006000000000000000c00003162bdc62c590800000280000030000000000000000018011412122ef0a343f86dfc000001823d7cf800c56132062b097000a257c408b65e2054e343029288281f3e97406f10ce143c53d16e037a1489c66000000c1d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d000a4a780805acc17a346e037886732e4013a8adc59104024bad000000698ea028602996e50151725008055a2a5b8081013a824397a346e03788670198b9640e5d3179bfd
private def o71q7x65 : List Note := unpackNotes 78 588 91 90 585 582 0x2d00a373f8e46e7f44074010008be56000001896800000a000000c00800400200100080040020011cc9cfc50df1f8a1ea002f0000000500000060000000000000006723ab485c7569228000000302f00000000000072167503c62c59081f3e98400000180de219cbc4a514681fc3706023d7cf80062b099018ac25c00144af8808b65e202a71a19ca1593b9177851a0bd1a33000000603788672f16bac9a052271b80ea0286014cb72821a0a7205b01478027c3ee047e4f080f9f4ba000a4a7948e8d94916e037a0bd1a33000000603788671f16bac9a00125d480ea0286014cb728c824e1e4090048204f87dc04100b598987fa15b0152dc0444524aa716f0af705c31
private def o71q7x66 : List Note := unpackNotes 82 588 91 90 585 582 0x14805223843244709a01a0080040022f00800426e139000000300200100080040023999a373f7646e7f5400000000197800000500000060000000000e47e28658fc50f50000bc00000280000030000001800000000391d5a3a63ab49140512bea000000c08b65e202a71a197852510501f3e974037886702528a340fe1b83011ebe7c0031584c80c5612e724e7322462c590823f279400000181f3e974001494f2f0402d6605e8d1b806f10ce05aeb2681489c6e03a80a180532dca086829c816c051e6a88721d45de14680805abc00000181fe856c054b7012b009d41205e8d1b806f10ce05aeb268004975203a80a180532dca3247025244c1d129f8a8345555f916e037201a08344320b1006820de219c04322059bcf0af705c49
private def o71q7x67 : List Note := unpackNotes 84 588 91 89 585 582 0xa4032fc16725f82da062008004560100240100080040020010a38524000000c008e68722383724470a200017800000000018000001ca373f5646e7f540002f00000140000018000000000018000393f1420c7e287a8018ac2640c5612e5e000002800000302895f1022d97881538d0c0a4a20a07cfa5d01bc43382528a341fc370672300f188ead24502996e9000000621a0a720b6028f2f04f87dc11f93c207cfa5d000a4a780805acc17a346e037886705aeb26829138dce52bff3518b16420532dd2000000c47025240744a7e5e09f0fb80805acc0ff42b6054b701002750482f468dc06f10ce0b5d64d00125d490866cd605a2ef0a24064b1fe856c3454b7010704846593c0120de219c16bac9a021501ce72fc1f8bdc69
private def o71q7x68 : List Note := unpackNotes 86 588 92 89 585 581 0xd13c28c513c2a40c54f0a88000014000000c008012008680400d004002001000001800852e5f82ae25f82e2001200240000000060000000000a0000006012238271223851000000000000014000000c0000000600002373ec62373faa0062b099031584b80000014000000c0a257c408b65e2054e343029288283021f9407346a202016b307f0dc1813a7e043f143d40a65b9421a0a720b6028f009f0f98000001847e4f0834251440a9c68602016b305e8d1b80de219c16bac9a0a44e370835c088756922814cb74800000188e04a480e894fc027c3ee02016b303fd0ad8152dc04009d4120bd1a3701bc43382d75934004975275b6e0950c58b21042996e90000003042016b302064f0697049c05cec0121fe856c0a96e0244ab83e9165e8d1b80de219c16bac9a0428ccb0587dbb45c9d
private def o71q7x69 : List Note := unpackNotes 84 588 92 89 585 582 0x740362e2f7162e30102155c2b200000033e010024010480400df6a744f097144f0ad0150000000500000034e002404800d00000000180e52fc14712fc1710015800900000000000002800000181c985a4ea24470a20fe50fe02016b307f0dc19788f5f3e0031584c818ac24c000000c00512be2045b2f102a71a181494414e4a64b3511b9fd5037886705aeb26829138dcbc75013f000000302996e5086829c82d80a3c027c3ee08fc9e10684a2881538d0c0402d667203434687e287a81bc43382d7593400497525e3a809f8000001814cb72847025240744a7e013e1f70100b5981fe856c0a96e02004ea09352fa7c743ab49140de218c000000c2d7593411a5a12563a80a180a65b940402d6600c9e0d212022d146cf0a27f03fd0ad8152dc0415707d222196ea31e862c58e80e82064f0680834923d6e00d04124a910587dbb45ca1
private def o71q7x70 : List Note := unpackNotes 78 588 92 90 585 582 0x29e00000184d44000005000000300d9696b171758b1718280a80000018000000a00000067c004809001be944f083144f0ad015000000028000001a700000060090120034000039182f03e25f82e2054e34301494414ac7d159a80240805acc0fe1b83011ebe7c0031584c80c5612e0000002800000180a257c4e50a73cc8911c2881538d0c02016b32f17a346e01bc433816bac9a052271b80ea027e000000602996e5043414e40b6028f004f87dc08fc9e13914c966a2373faa054b7010013a824bc5e8d1b806f10c600000060b5d64d00092ea4075014300a65b9411c094900e894fc013e1f700805acce421ffb487e287a8152dc040ab83e92f17a346e01bc431800000182d7593408d2d0901d4050c02996e500805acc00c9e0d02022d140f0a27f191f82ff21d5a48a054b705000000302091e52c440120837886701088b2614a0112c5994d180193c1a12090da0a94012084480100d9434661ccd
private def o71q7x71 : List Note := unpackNotes 70 588 92 90 582 582 0xc240000028000001806ca58b8b6c58b8c140540000000a00000067c004809000000600df4711fd18a2785680a831584b8000000a00000069c37247080241538d0c24a63e1c80340805acc0fe1b83011ebe7c072665eb044bf05c416c051e009f0fb959605e3100482a71a180402d6605e8d1b806f10ce05aeb2681489c6e03a809f800000180a65b94e56e1cf08911c2882d80a3c013e1f700805accbc3fd0ad80a96e020027504817a34660000006037886702d759340024ba901d4050c02996e53936b6ce22373faa00c9e0d02022d140f0a27f2f0ff42ae0000006054b70102ae0fa40bd1a3700de219c0b5d64d0234b424075014300a65b94a451c50887e287a8032783424601098818899e8b1b0ff42ae0000006054b7011d24280fa2e29fd5ac03788671516bac9a020805acc043c041e878b4972f1194b8d5dda2e18a1d01
private def o71q7x72 : List Note := unpackNotes 63 588 92 89 581 582 0x24000005000000300d951b32f7162e30501508f5f3e000000500000033e002404832cb3a00df4a94b0d144f0ad0150ea028602996e900000034e2b8154802409f0fb84a16f5da00d0402d660bd1a3701bc43382d75934e4927bf112fc1710750143014cb72959c3c812009027c3ee02016b303fd0ad8152dc04009d4120bd1a3701bc431800000185aeb269cba300a224470a20ea028602996e52f0805acc0193c1a0808b45078513f81fe855c000000c152dc0415707d20bd1a3701bc43382d75934e5b5b67111b9fd5078083d05a4b9797966534600c9e1100000030c02131044cf4581fe856c0a96e02121407d053fab580de219c16bac9a2251c50887e287a8169247adc01a08193c22000000605a41c2a9006822a5b8080c4661d86011043a5bb5a2e18a1d01
private def o71q7x73 : List Note := unpackNotes 54 588 92 25 581 581 0xcb2d0000000300d08b58b42c5c60a02a0ea028402996e8000000605702a8009013e1f6085bd76006d40f34d6144f0ad0150750142014cb740000003070f204004809f0fb1a674222003478c7e3817a346c037886605aeb26070fdcc097e0b881d405080532dc8497371a40091065f06078513f01fe85680a96e000ab83e805e8d1b00de218800000182d759305dbde98488e1440ea02841065f0605994d10032783018042600899e8a03fd0ab000000302a5b80048501f014fead4037886605aeb260210ecc08dcfeab21e020f0101bfa9c98b329a20064f08000000344601098020050b50b0ff42b4054b70022198761008ba7efe3cb2a6991d35
private def o71q7x74 : List Note := unpackNotes 51 588 92 26 584 582 0xdd7b29da2dc9e34a40940532dc82410c82d0000001806ca116b16858b8c1405406f10cc05aeb2800000033e0e56b3401202996e41219c042001be80f34d6144f0ad01501bc433016baca0000000d380c15e200480a65b9048afc7d6006878c7e3807fa15a0152dc00121407c7211da9784bf05c4037886602d759315854dcb000484197c180b329a2003278300c0213002267a2807fa15a0152dc10000001824280f8e46e33360911c288103788660620cbe0c8c09ba8e8078083c0037f5380b329a20032784000000181804260000a16a00ff42b402a5b8009121407c021a0258de88dcfea8068204dd474041e02100000001810906c8b2401208064f060109043507802a081a221ab2a6991d35
private def o71q7x75 : List Note := unpackNotes 44 588 92 26 581 582 0x6a664ced7278d2902501bc4330904320b4000000601b289a487a162e30501503fd0ad00a96e08000000cf808cb2700480de219848670108006fa18f43d8513c2b40540ff42b402a5b8200000034e0f296200120378866122bf1f5801a1065f0602cca68800c9e0c030084c1c89c067e12fc17101fe8568054b70056215b158012037886604197c18026ea3a01e020f000dfd4e02cca68800c9e10000000606010982d49e263bc24470a2012080605a5030a59cba0111ffd008521ebc17131dc22009ba8d800000180f01078441f39040585994d100193c182430084c00f439ffb8c460961d69
private def o71q7x76 : List Note := unpackNotes 39 588 92 26 580 582 0x35332676b93c6948128152dc0048248f59000000300d944d243d0b1718280a803278300c0213400000067c424ff980240a96e00241070aa0037d0c7a1ec289e15a02a00c9e0c030084d0000001a707e5e8600902a5b80090d3504400d0832f83004dd47403c041e023130f8d40604f9897e0b880193c1806010982b0132f1400900605a5014b39740223ffa01a0ff100af0f19004dd47403c04200000003046261f08e8d8446824470a20220c80eec2a0090429672e808223ffc000000303200af5280241026ea3a020f010780641e3b84c460961d6d
private def o71q7x77 : List Note := unpackNotes 34 588 92 26 581 582 0x35212039b93c6948128032783048248f59000000300d946c0c8c0b1718280a809ba8e8078084000000067c3049bc80240193c18241070aa0037d1434328289e15a02a026ea3a01e02100000001a703645920090064f06090d3504400d00605a5014b39740223ffa01a0ff109418e355097e0b8804dd47403c041e00b6901001208064f060100c0b4a36074651474273dd00b855f1b5014b39740223ffc0000003221a0ff1006238f72d0911c268108290534f0c01a0a41c6f04c460961d71
private def o71q7x78 : List Note := unpackNotes 30 588 92 26 580 581 0x45212039b93c69481280327830041c2ac000000601a12550d02c5c60a02a026ea3a01e02100000001806c8b2401200c9e0c034d4110036a1636b18513c2b405404dd47403c04200000003016d20200240193c1868796470006851fcb880a59cba0111ffd00d07f88345fff14097e0b88204dd474083c041e03a30250c8044e0746514484e7ba00204204141852ce5d0088fff0000000c10d07f880743418ead6841add9d
private def o71q7x79 : List Note := unpackNotes 27 588 92 26 580 582 0x35143e27b93c694812809ba8e84820e156000000300d9475e2e60b1718280a829672e80447ff800000067c00af52802404dd4742434d41100375163f054289e15a02a0a59cba0111ffe00000019f08ed050009013751d250f2c8e000d0406b5a30d8ab15b10074651404e7ba015931934b84bf05c402410447ff40321222fd8054101e44c003211fb118024103a3286000000604273dd00083418ead6841add9d
private def o71q7x80 : List Note := unpackNotes 23 588 92 26 581 582 0x6a287c4f7278d290250223ffa09029a782000000601b28ebc5cc162e30501501d19450139ee88000000cf8634f630048111ffd04833f30a006d22c7e0a8513c2b4054074651404e7ba200000032e06a22540120447ff43210ebd6001a080d6b46130eac1320079130088bae5ee0105b4e7425f82e20120c416d9c50128203c8988000000c0a420a3ccd6841adda1
private def o71q7x81 : List Note := unpackNotes 19 588 92 25 581 582 0x1af49187b93c69481281d1945090534f04000000c036560d998058b8c140543ab04c803c8988000000cf847ec4600903a328a1219f9850036952662f8513c2b405471d5826401e44c40000006049a1540092c1d19450d10ebd6001a0a45f5680009044924f3011ee32b80624693a2e980319dd1
private def o71q7x82 : List Note := unpackNotes 18 588 92 25 580 69 0x117a48c3dc9e34a4094a0e8ca2850cfcc30000000c034a9d4fc90b1718280a947560990a07913100000018a1268550024a0e8ca28510ebd6001b14e771c0513c2b40543ab04c803c8988000000c0d233e00120746514486b5df002a12493cc0f7195c04693a2e980319dd1
private def o71q7x83 : List Note := unpackNotes 17 588 92 25 580 69 0x6bd2461ee4f1a5204a503c8980480f6ecc000000601bd4ea7e4858b8c14054a249279851ee32c0000000d71cf5524012503c8980482ee76400d8a73b8e0289e15a02a12493cc0f7196000000060c831f600901e44c001ad77c00a823455a12297a5ce980319dd5
private def o71q7x84 : List Note := unpackNotes 14 588 92 25 580 70 0x1ac86dddb93c6948128a2492798480f6ecc000000601b4b90f2102c5c60a02a38fd6e2a0a11a2ae00000019706e37d4012289249e6120bb9d9003519a47f680a2785680c823455c000000300bd1a700484924f31a679732e980319ded
private def o71q7x85 : List Note := unpackNotes 11 588 92 25 580 69 0x6b21b776e4f1a5204a508d156848c965ce000000601b9721e42058b8c1405409266381bcde10000000cf34fa9ac012508d156848a9ed3600d2ed81ca10513c2a409521e723ee980319df1
private def o71q7x86 : List Note := unpackNotes 10 588 92 25 580 69 0x22c86dddb93c6948129423455a0a2a7b4c8000001806a5b8bcba162e305015024998e06f378400000030cc42e1d0049423455a01c21fa00352e1ede4fdcf3c1e15
private def o71q7x87 : List Note := unpackNotes 9 588 64 25 580 69 0x22c86ddd8e67c6ca0129423455a00143843f60100d2a5704540b8bc70402a049331c001bcde10040dbce340002411a2ad00128cf7483fb9f3e0e21
private def o71q7x88 : List Note := unpackNotes 9 588 64 25 579 68 0x6ab69332399f1b2804aa09266380243843f60100d96e48ea017178e08054352e118001cd2b100800b0b5800048124cc70008cf7483fb9f3e0e21
private def o71q7x89 : List Note := unpackNotes 8 588 64 25 580 68 0x355b49991ccf8d9402550e6958001209d71880806ab7247500b8bc70402a079a7ec00909d71880806839a5600004105203fb9f3e0e21
private def o71q7x90 : List Note := unpackNotes 7 588 64 25 580 68 0x35033a3d1ccf8d940255079a7ec00a09d71880806ccfcb242017178e0806409d7188080681e69fb0004105203fb9f3e0e21
private def o71q7x91 : List Note := unpackNotes 5 64 64 25 580 68 0x4a06747a399f1b2824a0f34fd800128bd1ac8020c60235c817178e0831a0eecf23fb9f3de0e98
private def o71q7x92 : List Note := unpackNotes 4 588 64 25 580 68 0x25033a3d1ccf8d940255518ae380041820940403538f7a6444ffd6e0e49
private def o71q7x93 : List Note := unpackNotes 4 588 64 25 579 68 0xd2dfd624733e36500947d736d0008304128080698f7a6444ffd6e0e49
private def o71q7x94 : List Note := unpackNotes 4 588 64 25 579 67 0x52dfd624733e36500947d736d000486aa18080691a478244ffd6e0e49
private def o71q7x95 : List Note := unpackNotes 4 588 64 25 579 68 0xd066dca8733e3650094149d13000486aa18080691a478244ffd6e0e49
private def o71q7x96 : List Note := unpackNotes 4 588 64 24 579 67 0x50cdb950e67c6ca012852744c001ac288c04034f47c6244ffd6e0e49
private def o71q7x97 : List Note := unpackNotes 4 588 64 23 579 67 0x519b72a1ccf8d94025149d13000721db00201a50636644ffd6e0e49
private def o71q7x98 : List Note := unpackNotes 4 588 64 23 579 68 0xd6d82581ccf8d94025154883800721db00201a50636644ffd6e0e49
private def o71q7x99 : List Note := unpackNotes 3 64 349 23 580 68 0x96d8258393c694892473ee8020a0c6cd13fd6c10ea4
private def o71q7x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b0724
private def o71q7x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b0724
private def o71q7x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f973e
private def o71q7x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
private def o71q7x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f973e
def plan71q7 : List Round := [(10,o71q7x0),(61,o71q7x1),(119,o71q7x2),(348,o71q7x3),(543,o71q7x4),(1166,o71q7x5),(2947,o71q7x6),(3848,o71q7x7),(7809,o71q7x8),(11774,o71q7x9),(14245,o71q7x10),(20332,o71q7x11),(32877,o71q7x12),(50489,o71q7x13),(57691,o71q7x14),(83963,o71q7x15),(105882,o71q7x16),(118326,o71q7x17),(162292,o71q7x18),(197743,o71q7x19),(261426,o71q7x20),(368872,o71q7x21),(433585,o71q7x22),(468962,o71q7x23),(546165,o71q7x24),(588159,o71q7x25),(679364,o71q7x26),(1083936,o71q7x27),(1227083,o71q7x28),(1467814,o71q7x29),(1555421,o71q7x30),(2053685,o71q7x31),(2166190,o71q7x32),(2531555,o71q7x33),(2941299,o71q7x34),(3240818,o71q7x35),(3732271,o71q7x36),(4277607,o71q7x37),(4472013,o71q7x38),(5545264,o71q7x39),(5781200,o71q7x40),(6275577,o71q7x41),(6534330,o71q7x42),(8258831,o71q7x43),(10304056,o71q7x44),(11063491,o71q7x45),(11458577,o71q7x46),(12280398,o71q7x47),(13595036,o71q7x48),(14055844,o71q7x49),(16538025,o71q7x50),(18176960,o71q7x51),(19934794,o71q7x52),(21817143,o71q7x53),(22473252,o71q7x54),(24530581,o71q7x55),(25978498,o71q7x56),(26726033,o71q7x57),(30708545,o71q7x58),(37011975,o71q7x59),(38978966,o71q7x60),(39991354,o71q7x61),(42075163,o71q7x62),(50015053,o71q7x63),(53741324,o71q7x64),(60409697,o71q7x65),(61814515,o71q7x66),(64697512,o71q7x67),(69209634,o71q7x68),(75588028,o71q7x69),(80653661,o71q7x70),(85969737,o71q7x71),(89656928,o71q7x72),(95408521,o71q7x73),(103502487,o71q7x74),(107737340,o71q7x75),(116595554,o71q7x76),(128423603,o71q7x77),(130893217,o71q7x78),(143779788,o71q7x79),(146467188,o71q7x80),(154755766,o71q7x81),(160473625,o71q7x82),(169345680,o71q7x83),(181741270,o71q7x84),(188188231,o71q7x85),(191475284,o71q7x86),(198178383,o71q7x87),(219346552,o71q7x88),(234371394,o71q7x89),(242166869,o71q7x90),(258339575,o71q7x91),(266723142,o71q7x92),(279679019,o71q7x93),(307000902,o71q7x94),(311742141,o71q7x95),(356925699,o71q7x96),(373025107,o71q7x97),(401060175,o71q7x98),(418622279,o71q7x99),(436754938,o71q7x100),(442928057,o71q7x101),(461840496,o71q7x102),(494699149,o71q7x103),(515237580,o71q7x104),(536408990,o71q7x105),(543609010,o71q7x106),(565644440,o71q7x107),(588343089,o71q7x108),(603850478,o71q7x109),(611718133,o71q7x110),(660550758,o71q7x111),(703429984,o71q7x112),(712250315,o71q7x113),(730139562,o71q7x114),(757602647,o71q7x115),(785833279,o71q7x116),(795416501,o71q7x117),(854769496,o71q7x118),(875272801,o71q7x119),(906716613,o71q7x120),(949950439,o71q7x121),(1006145595,o71q7x122),(1052867449,o71q7x123),(1113536148,o71q7x124),(1163928766,o71q7x125),(1202831123,o71q7x126),(1242700611,o71q7x127),(1269825410,o71q7x128),(1325404700,o71q7x129),(1368271485,o71q7x130),(1397421386,o71q7x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q7 : Segment.Describes 6 13 1330644130 1417710524 4 (result 6 13 plan6q7).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q7 : Segment.Describes 71 13 1330644130 1417710524 4 (result 71 13 plan71q7).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value7 : ones 6697415 (unionWord (result 6 13 plan6q7).2 (result 71 13 plan71q7).2)=6648610 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual7 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+7))+87))).card=6648610 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=7) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q7 good71q7 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value7
end PrimeFourthUniversal.Cross.Split87
namespace PrimeFourthUniversal.Cross.Net.Local
private def o6q8x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o6q8x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o6q8x2 : List Note := unpackNotes 27 582 70 70 582 70 0x3416e59450430904245040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o6q8x3 : List Note := unpackNotes 37 582 71 71 583 582 0x29038f6b202270212d60c2768506680801002004008e73935205609000005060000002a226408060601418100401004010040100401005942ea08281
private def o6q8x4 : List Note := unpackNotes 42 582 71 72 584 582 0x21f0109008264c0c69b2a0a0d5d63d5f881380c4809028334000001c8a40ac12000c000a0c00000054b264080603005060401004010040100401004015085d410281
private def o6q8x5 : List Note := unpackNotes 44 582 72 73 584 582 0x9808c69d2753280904c60480634d0140d5d4477100904d60480a0668001800039124a40241378000180140c00000064951902008060180080200802008020080200ac20ba820281
private def o6q8x6 : List Note := unpackNotes 44 582 72 74 579 582 0x4c3110753280904c604834d00a06aea00dc40241358120140cd00000c003910a5201209bc000006000000325546408020180600200802008020080200802e14175040281
private def o6q8x7 : List Note := unpackNotes 44 582 72 75 579 581 0x340eea6500120036a01aa03d7100090340334000000145290120062400000140c00000049ba8c82010080281820100804020100804060061274175080281
private def o6q8x8 : List Note := unpackNotes 44 582 72 76 579 582 0x4c312a65012098c09069a01aba83f5c4024135812019a000000e46d2520120031378000002818000000c9234640802018060020080200802008020080295d05d4100281
private def o6q8x9 : List Note := unpackNotes 44 582 72 76 579 582 0x98620c1a9940482630241a6806aea3217100904d60480668000003923e94804826f0000018000000ca5446408020180600200802008020080200802e2105d4100281
private def o6q8x10 : List Note := unpackNotes 44 582 72 77 579 582 0x310b96a6503e090120d340357510d5c409c120240050334000006001c92825205609000001800140c00000054e151902018006000503020080200802008020080200a2320ba8200281
private def o6q8x11 : List Note := unpackNotes 44 582 72 77 579 581 0x343f9a994004800da806a88f971000903403340000003814a404800624000000503000000128848c820100800a0608040201008040201018006186d05d4200281
private def o6q8x12 : List Note := unpackNotes 44 582 72 78 579 581 0xd117b5328009000018da8005035436f5c40000312068005033400000021f25202412000000140c00000000624c2e8c8201008005030402010080402010080c00184f020ba8400281
private def o6q8x13 : List Note := unpackNotes 44 582 72 78 579 582 0xc46c0d4ca07c120240018d3400281aba90b5710270006240480050334000001c984d2902b0006240000002818000000aa7711902018003000140c080200802008020080200802f2a41750400281
private def o6q8x14 : List Note := unpackNotes 44 582 72 79 579 582 0x311079a9940f8240480018d3400140d5d46015c409c120240334000001c93b0948158240000300000503000000153c9d19020180018000503020080200802008020080200a2a882ea0800281
private def o6q8x15 : List Note := unpackNotes 44 582 72 79 579 582 0x26188be4d4ca0241318120d340357527197100904d6048002819a000018000393c8d2900904de00000180005030000001945451902008060180080200802008020080200b27282ea0800281
private def o6q8x16 : List Note := unpackNotes 44 582 72 79 579 582 0x3126dda9940f82404834d00d5d4f115c409c1202400140cd00000c0001ca29a9481582400000180005030000001564d919020180018000503020080200802008020080200bf9e82ea0800281
private def o6q8x17 : List Note := unpackNotes 44 582 72 80 579 581 0xd1e04d4ca0024006d4035444ed71000903403340000003264948090001890000000281800000093f968c820100800140c100804020100804020300018471a82ea1000281
private def o6q8x18 : List Note := unpackNotes 44 582 72 80 579 581 0xd2258d4ca0024000018da800140d519205c400000c481a000503340000003f8e94809048000000140c0000000018947128c820100800140c100804020100804020300018618682ea1000281
private def o6q8x19 : List Note := unpackNotes 44 582 72 80 579 581 0xd3222d4ca00000c4800da800140d51fb55c400240d0002819a0000000018470a94809048000000140c00000000189617e8c820100800140c10080402010080402030001876d482ea1000281
private def o6q8x20 : List Note := unpackNotes 44 582 72 81 579 582 0x26188fd3b5328090000c4c604834d000140d5d48dcd710090000c4d6048000a0668000003930bb4a402400031378000000140c00000064ed991902008060180080200802008020080200a74620ba82000281
private def o6q8x21 : List Note := unpackNotes 44 582 72 81 579 582 0x3123646a6503e0901200018d3400050357530a95c409c120240334000001c9db12520560900000018000140c000000553a25190201800060000503020080200802008020080200b76aa0ba82000281
private def o6q8x22 : List Note := unpackNotes 44 582 72 82 579 582 0x9862309a6a65012098c09069a01aba8ed417100904d6048000503340000003000e49d0a94804826f000000180000a06000000326ed2464080201806002008020080200802008028247417504000281
private def o6q8x23 : List Note := unpackNotes 44 582 72 82 579 581 0xd1da0b5328009001b500d5139cd7100090340334000000376725202400018900000000a060000002504868c82010080005030402010080402010080c000184674a0ba84000281
private def o6q8x24 : List Note := unpackNotes 44 582 72 82 579 582 0x261893991a9940482630241a6806aea6ebc5c4024135812019a000000e50480948048000313780000000a06000000328ce546408020180600200802008020080200802a41b417504000281
private def o6q8x25 : List Note := unpackNotes 44 582 72 82 579 581 0xd3756b53280090000018da800050354822e5c400000312068000503340000004670a5202400018900000000a0600000025482e8c82010080005030402010080402010080c00018585d20ba84000281
private def o6q8x26 : List Note := unpackNotes 44 582 72 82 579 582 0x31410fb53281f048090000634d0000a06aea8ccf5c409c120240334000001ca90512902b000062400000002818000000aac2d9190201800030000140c080200802008020080200802cc21417504000281
private def o6q8x27 : List Note := unpackNotes 44 582 72 83 579 582 0x261891980d4ca0241318120d3403575290097100904d6048066800000392c2c92900904de00000018000050300000019330791902008060180080200802008020080200a8b6482ea08000281
private def o6q8x28 : List Note := unpackNotes 44 582 72 83 579 581 0x34a3f36a6500120000018da8000281aa2c2817100090340334000000330692901200006240000000140c0000004a8b5c8c82010080002818201008040201008040600006170b6417508000281
private def o6q8x29 : List Note := unpackNotes 44 582 72 83 579 582 0x312c245a9940f82404834d00d5d4cc085c409c120240334000001ca8b5694815800018900000000503000000155c2c91902018000180000503020080200802008020080200b721682ea08000281
private def o6q8x30 : List Note := unpackNotes 44 582 72 83 579 582 0x3132fe5a9940f82404834d00d5d545995c409c120240334000001cae15c94815824000003000000503000000156e4211902018000180000503020080200802008020080200ba6bc82ea08000281
private def o6q8x31 : List Note := unpackNotes 44 582 72 84 579 582 0x3128b14d4ca07c120241a6806aea5c271710270480900002819a00001800001c9b9044a40ac12000000c000000a060000002a74d6d19020180000c0000140c0802008020080200802008029a45905d410000281
private def o6q8x32 : List Note := unpackNotes 44 582 72 84 579 581 0xd2e11ad4ca0024006d403546e3c971000903403340000003a6ae94809000018900000000281800000094d2248c8201008000140c1008040201008040203000018515ca82ea10000281
private def o6q8x33 : List Note := unpackNotes 44 582 72 84 579 581 0xd371c6d4ca00240000018da8000140d51d3455c4000000c481a0000503340000004d21c948090480000000140c000000000189515c28c8201008000140c10080402010080402030000185f15c82ea10000281
private def o6q8x34 : List Note := unpackNotes 44 582 72 84 579 582 0xc4e99b353281f04809000018d340000a06aea9a3f5710270000189012000050334000001ca8add4a40ac000062400000000a060000002abe2a919020180000c0000140c080200802008020080200802dcf3105d410000281
private def o6q8x35 : List Note := unpackNotes 44 582 72 84 579 582 0x98629a3b9a9940482630240000634d0000281abaa8acb5c4024135812019a000000e57c5325201209bc0000001800002818000000cb73c946408020180600200802008020080200802f373105d410000281
private def o6q8x36 : List Note := unpackNotes 44 582 72 85 579 582 0x3128abc6a6503e090120d34035752f8945c409c12024000050334000000c0001c9b9e2a52056090000000180000140c00000054f372519020180000600000503020080200802008020080200a30bc20ba820000281
private def o6q8x37 : List Note := unpackNotes 44 582 72 85 579 582 0x261897c42b53280904c604834d0000140d5d4dcec97100904d60480000a06680000000c00393cdc54a40241378000000180000140c00000065185d51902008060180080200802008020080200a82aaa0ba820000281
private def o6q8x38 : List Note := unpackNotes 44 582 72 85 579 581 0x34dce91a994004800da806a8f36cd7100090340334000000461714a404800006240000000050300000012a0aa28c82010080000a06080402010080402010180000614ff0105d420000281
private def o6q8x39 : List Note := unpackNotes 44 582 72 85 579 582 0x313cda46a6503e090120d34035754615f5c409c120240334000001ca82a7252056000018900000000140c000000554fef119020180000600000503020080200802008020080200b411ea0ba820000281
private def o6q8x40 : List Note := unpackNotes 44 582 72 85 579 582 0x2618a30a8353280904c604834d00d5d5414f17100904d60480668000003953fb84a40241378000000180000140c00000065a08e91902008060180080200802008020080200b649120ba820000281
private def o6q8x41 : List Note := unpackNotes 44 582 72 85 579 582 0x2618a8296b53280904c604834d00d5d54fe997100904d60480000a06680000000c0039682364a4024137800000c00000065b247d1902008060180080200802008020080200baed7a0ba820000281
private def o6q8x42 : List Note := unpackNotes 44 582 72 85 579 582 0x3153f976a6503e090120d340000503575682235c409c1202400005033400000006001cb648da52056090000000180000140c00000055d76b119020180000600000503020080200802008020080200bd5b7a0ba820000281
private def o6q8x43 : List Note := unpackNotes 44 582 72 86 579 582 0x4c00001989a0859a99400000c241318120d340000281aba9b24217100904d604800005033400000003000e4ebb5094804826f00000001800000a06000000327ab6c464080201806002008020080200802008029b19d4175040000281
private def o6q8x44 : List Note := unpackNotes 44 582 72 86 579 582 0x98626c8fa6a650000030904c604834d00000a06aea75d955c40241358120000140cd00000000c00393d5b425201209bc000006000000329b19a46408020180600200802008020080200802c182a4175040000281
private def o6q8x45 : List Note := unpackNotes 44 582 72 86 579 582 0x66275d876a6503e090120d340000281aba9ead55710270480900000a066800000006001ca6c6592902b04800000006000002818000000ab0609d19020180000300000140c080200802008020080200802cfc5c4175040000281
private def o6q8x46 : List Note := unpackNotes 44 582 72 86 579 581 0xd3d5a3b5328009001b500d526c611710009034033400000060c11a520240000189000000000a06000000259f8b08c820100800005030402010080402010080c0000186b98a20ba840000281
private def o6q8x47 : List Note := unpackNotes 44 582 72 86 579 581 0xd4d8bab532800900000018da8000050354c18115c400000031206800005033400000067e2a2520241200000000140c0000000000625ae6208c820100800005030402010080402010080c00001873502a0ba840000281
private def o6q8x48 : List Note := unpackNotes 44 582 72 86 579 581 0xd60c0135328000000c4800da8000050354cfc425c400240d00000a0668000000000186b9862520241200000000140c0000000000625cd4028c820100800005030402010080402010080c0000187fa85a0ba840000281
private def o6q8x49 : List Note := unpackNotes 44 582 72 87 579 582 0x3133f0d1a9940f800001890120d340000140d5d4d72fa5c409c00000c48090000050334000001c9cd3fa9481580000189000000000503000000153fd41d190201800001800000503020080200802008020080200a0ff0282ea080000281
private def o6q8x50 : List Note := unpackNotes 44 582 72 87 579 582 0x3135cbada9940f824048000018d340000140d5d4e69eb5c409c120240334000001c9fea0694815824000000300000005030000001541fdf9190201800001800000503020080200802008020080200a6d2b482ea080000281
private def o6q8x51 : List Note := unpackNotes 44 582 72 87 579 582 0x26189cd3b8d4ca0241318120d34035753fd3c57100904d604800002819a000000180003941fde92900904de00000001800000503000000194da55d1902008060180080200802008020080200aaaba482ea080000281
private def o6q8x52 : List Note := unpackNotes 44 582 72 87 579 582 0x98627fa71353280904c604834d0000050357541fd9d7100904d604800002819a00000000c00394da54d2900904de0000030000001955573d1902008060180080200802008020080200aecc0882ea080000281
private def o6q8x53 : List Note := unpackNotes 44 582 72 87 579 582 0xc507f596a6503e090120d340000140d5d5369405c409c120240000140cd000000006001caaab969481582400000001800000503000000155d9805190201800001800000503020080200802008020080200b3374082ea080000281
private def o6q8x54 : List Note := unpackNotes 44 582 72 87 579 582 0x980000198a6d266d4ca0000030904c604834d000005035755556e17100904d604800002819a00000000c00395d97f52900904de0000000180000050300000019666e751902008060180080200802008020080200b4c18c82ea080000281
private def o6q8x55 : List Note := unpackNotes 44 582 72 87 579 582 0xcc5555aa6a6503e090120d340000140d5d5765ea5c409c120240000140cd0000000c0001cb3373294815824000000018000005030000001569830d190201800001800000503020080200802008020080200b995ec82ea080000281
private def o6q8x56 : List Note := unpackNotes 44 582 72 87 579 581 0x35765dc6a6500120036a01aa666e1d71000903403340000006982fd290120000062400000000140c0000004b995e48c82010080000281820100804020100804060000061e7e094175080000281
private def o6q8x57 : List Note := unpackNotes 44 582 72 87 579 582 0x2618b336f0d4ca0241318120d34035756982b57100904d604806680000039732bbd290090000031378000000005030000001979f8151902008060180080200802008020080200bebd4e82ea080000281
private def o6q8x58 : List Note := unpackNotes 45 582 90 90 584 582 0x4d6cb0283b2c0a0d9b4d3bdd23472c0a62b207c120241a68000001aba8732b7500001c409c12024000000cd000000721e7e01400002902b048000000006000000280000060000002a1f5ea4400001902018000003000000140000030200802008020080200802008902d49000001750400000281
private def o6q8x59 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9a93c9d1c72c0a62b200240000000636a0000014000003541e7def40000710009034000000cd00000003ebd408000052024000001890000000000a000001800000091205a7200000c8201008000005000000c10080402010080402030000006056e2c4800000ba8400000281
private def o6q8x60 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366a4ef0e4bcb0298ac8009000000018da8000005000000d507d7a3900001c40000000312068000005000000cd0000000481694800005202412000000000140000030000000000018915b8af200000c8201008000005000000c1008040201008040203000000605b80da800000ba8400000281
private def o6q8x61 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ccb028366a4ed4d0dcb0298ac80000000c4800da8000005000000d50902ce100001c400240d000000a0000019a000000000006056e2b4800005202412000000000140000030000000000018916e034a00000c8201008000005000000c1008040201008040203000000605de142800000ba8400000281
private def o6q8x62 : List Note := unpackNotes 45 582 90 90 579 581 0x4b0283b2c0a0d9a938fcee72c0a62b20024006d4000000d50adc52100001c400240d000000a0000019a00000000000605b80ca800005202412000000000140000030000000000018917784ea00000c8201008000005000000c10080402010080402030000006062c58c800000ba8400000281
private def o6q8x63 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3693549e672c0a62b207c000001890120d340000028000006aea2dc0534000071027000000624048000005000000cd000000722ef099400002902b000000624000000000280000060000002a3162c2400001902018000003000000140000030200802008020080200802008ead239000001750400000281
private def o6q8x64 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366a4d08983cb0298ac80000000c4800da8000005000000d50bbc21d00001c40000000312068000005000000cd000000062c57c8000052024000001890000000000a000001800000091d5a45200000c8201008000005000000c1008040201008040203000000607e2876800000ba8400000281
private def o6q8x65 : List Note := unpackNotes 45 582 90 90 579 582 0x4a581419960506cda4ce291bcb0298ac81f04809000000634d000000a000001aba8c58ab100001c409c12024000000cd000000723ab487400002902b000000624000000000280000060000002a3f14374000019020180000030000001400000302008020080200802008020091b9fc9000001750400000281
private def o6q8x66 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366d264a269e5814c5640482630241a68000001aba8ead1d500001c402413581200000066800000391f8a19a000014804826f0000000018000000a0000018000000c91b9fbd00000640802018000001800802008020080200802009223845000001750400000281
private def o6q8x67 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366d25b50a0e5814c5640482630241a68000001aba8fc508500001c4024135812000001400000334000000003000e48dcfd6800005201209bc00000000018000000c9223839000006408020180000018008020080200802008020092fc169000001750400000281
private def o6q8x68 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366a4ade1e9cb0298ac8009001b500000035446e7d940000710009034000000cd0000000911c148000052024000001890000000000a0000018000000925f82b200000c8201008000005000000c100804020100804020300000060a27852800000ba8400000281
private def o6q8x69 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366d24f1d3ce5814c5640482630241a68000001aba92237e100001c4024135812000000668000003925f829a00001480480000031378000000000a0000018000000c944f0950000064080201800000180080200802008020080200962e2f9000001750400000281
private def o6q8x70 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36926bb8ef2c0a62b207c120241a68000001aba92fc10500001c409c12024000000cd00000072513c21400002902b048000000006000000280000060000002a58b8bb4000019020180000030000001400000302008020080200802008020097aab79000001750400000281
private def o6q8x71 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b4928535396053159012098c09069a0000006aea513c0f400007100904d6048000005000000cd000000000c00392c5c5ba000014804826f0000000018000000a0000018000000c97aab6d0000064080201800000180080200802008020080200993a0fd000001750400000281
private def o6q8x72 : List Note := unpackNotes 45 582 90 90 579 582 0x94b0283b2c0a0d9b4913241b9605315903e090120d340000028000006aea58b8a4400007102704809000000a0000019a000000030000725eaad7400002902b048000000006000000280000060000002a64e83c400001902018000003000000140000030200802008020080200802009a4f0b5000001750400000281
private def o6q8x73 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366a47a98e1cb0298ac8009001b50000003545eaac540000710009034000000cd0000000c9d0708000052024000001890000000000a00000180000009349e14a00000c8201008000005000000c100804020100804020300000060dff8d8800000ba8400000281
private def o6q8x74 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b3691bad2872c0a62b207c120241a68000001aba993a09900001c409c12024000000cd00000072693c26400002902b000000624000000000280000060000002a6ffc68400001902018000003000000140000030200802008020080200802009e5f201000001750400000281
private def o6q8x75 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366d2311cefe5814c5640482630241a68000001aba9a4f05100001c4024135812000000668000003937fe322000014804826f0000000018000000a0000018000000c9e5f1f500000640802018000001800802008020080200802009f9d3f9000001750400000281
private def o6q8x76 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cda4599203cb0298ac81f04809069a0000006aea6ffc52400007102704809000000a0000019a00000003000072797c79400002902b048000000006000000280000060000002a7e74fb40000190201800000300000014000003020080200802008020080200a236add000001750400000281
private def o6q8x77 : List Note := unpackNotes 45 582 90 90 579 582 0x9812960507658141b369130461f2c0a62b20241318120d340000028000006aea797c66400007100904d6048000005000000cd000000000c00393f3a7ba000014804826f0000000018000000a0000018000000ca236ad10000064080201800000180080200802008020080200a5af345000001750400000281
private def o6q8x78 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366a439115dcb0298ac8009001b50000003547e74e540000710009034000000cd000000111b5608000052024000001890000000000a000001800000094b5e66a00000c8201008000005000000c1008040201008040203000000613345c8800000ba8400000281
private def o6q8x79 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366d2179030e5814c5640482630241a68000001abaa236a7900001c402413581200000066800000394b5e65200001480480000031378000000000a0000018000000ca668b810000064080201800000180080200802008020080200aa30c39000001750400000281
private def o6q8x80 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b36906953bf2c0a62b207c120241a68000001abaa5af2e100001c409c12024000000cd0000007299a2dc400002902b048000000006000000280000060000002aa8c30b40000190201800000300000014000003020080200802008020080200aafaa45000001750400000281
private def o6q8x81 : List Note := unpackNotes 45 582 90 90 579 582 0x4c094b0283b2c0a0d9b4802de8996053159012098c09069a0000006aea99a2ca400007100904d6048000005000000cd000000000c0039546183a000014804826f0000000018000000a0000018000000caafaa390000064080201800000180080200802008020080200ad69481000001750400000281
private def o6q8x82 : List Note := unpackNotes 45 582 90 90 579 581 0x12c0a0ecb028366a4073b68cb0298ac8009001b5000000354a8c2f540000710009034000000cd000000157d5148000052024000001890000000000a000001800000095ad28e200000c8201008000005000000c10080402010080402030000006178b678800000ba8400000281
private def o6q8x83 : List Note := unpackNotes 45 582 90 90 579 582 0x12960507658141b369095eefb2c0a62b207c120241a68000001abaaafa9e100001c409c12024000000cd00000072b5a519400002902b000000624000000000280000060000002abc5b3840000190201800000300000014000003020080200802008020080200b1b1475000001750400000281
private def o6q8x84 : List Note := unpackNotes 45 582 90 90 579 582 0x130252c0a0ecb028366d215e56265814c5640482630241a68000001abaad6941d00001c402413581200000066800000395e2d9a2000014804826f0000000018000000a0000018000000cb1b14690000064080201800000180080200802008020080200b554701000001750400000281
private def o6q8x85 : List Note := unpackNotes 45 582 90 90 579 582 0x4a58141d960506cda43f3fe2cb0298ac81f04809069a0000006aeabc5b22400007102704809000000a0000019a0000000300183a252060e8939cb1b145900000a40ac120000000018000000a0000018000094db9e82536e762ad551bd4000019020183bee2900efb89c000003020080200982db8501305b70602008025db8d8404bb71af80b738bc1000001750400000281
private def o6q8x86 : List Note := unpackNotes 44 582 90 90 580 581 0x12c0a0ecb028366a44cac18cb0298ac8009001b5000000354c6c50440000710009034000000cd00002536e7a094db9d86aa8dca0000148090000006240000c16dc48000006182db83000176e36105db8d7c4b738bb1000006411685f32043469518139390fa00000182681613c0874cd1b02014125a92050496a38100805601ff2835807fce2782fa9100000175
private def o6q8x87 : List Note := unpackNotes 43 582 90 91 580 581 0x258141d960506cd48617fdccb0298ac800900000000c6d40000014000003546aa8d3a00003880000000312068c16dc480000066860b6e0c0002edc6c205db8d7c1b9c5d0800005205a17cc89160f5d5121a0584f00e99a36004125a9a00000184125a8e0002c03fe505807fce198616f400001904681613c0869aeaf8128c5721000000c114871d3022d6835e040f34fdc099e3aea811aaa2c7021a9708e041cd2b040c9cc1a1912109f4e5d00000175
private def o6q8x88 : List Note := unpackNotes 38 582 90 91 580 582 0x260492c0a0ecb028366d21fa648b2c0a62b2024131812000000634d0000005000000d5d4dce2d74000071009000000313581242a4ae20000019a1a0584f00e99a36004125a920824b51ce511ae98400002901cd2b040e60d0c89ac092663c0d02c2780d35d5f0518ae420000018290e3a605ad06bc01e69fb833c75d50355458e22b6e19c200000c81925a1b1e241d04eb8c60000019a0869aeaf80ca285c751208b5a0d78081e69fb80ca0044310000017d
private def o6q8x89 : List Note := unpackNotes 33 583 90 92 580 582 0x12258141d960506c6d211b77059605314c84125a923e2092d470901200000030d34000000a00000195d47133eaa000038833c75d52713fad878480e69582121a7808d000000c68340b09e01a6babe0518ae3a0bdd76521144dd56525648b5d00000a419e3aea8d8653d52c25d039a5608b8681613c643eb9b6a0219da169000000c98eeb2dfc034d757c44518ae3a0f239e78ae124ea7d439e800002a64190bd1ac50d041a6babe03225717d2000002c1
private def o6q8x90 : List Note := unpackNotes 30 583 90 26 581 582 0x9800000009258141d2c0a0d8da4656ed74b0298a64518ae3824acece084c6079a7ec242f46b1069a0f4e5f80000032ba9f4c54000001c428c571c073cf1584ce079a7ec2469e023000000634293527013b5b6303eb9b6829f4e380eb78d146533807d00000521462b8e010e4d69212081e69fb01149a938020a4e8980415be5200000060434327d8593b5b630d1f5cdb40e27165dc2498cc9286800000ce9
private def o6q8x91 : List Note := unpackNotes 30 583 93 28 583 581 0x6f7a50776fc33b14ca50079a7ec062a5dc04b02836352105f49212c0a62990518ae38039e78ac2401e69fb00d3c0440da82a8d3e400000065426700d6000003881462b8e00726b49090079a7ec683e62d9800000063406864fb013b5b6300fae6da1229f4e380633ba7af02dc33dc0000014821462b8e0204ca0290908079a7ec081a193ec080a4e898089035533e000000189084ed6d8c083eb9b680809c9a5424217d25bc000000ce9
private def o6q8x92 : List Note := unpackNotes 25 583 64 28 580 70 0x4a68c93d5873b8b3128a1462b8e001202601e609b0948d1b489aa287026c25388c8a29f4e38003e3a5565f001228518ae38004824355140069a0aa34f9012b88f2e5980e048a7d38e00138cc08df40048a1462b8e001206b0a23011a281a193ec00280a4e89800a89502610005c9ad08d580093488192cc2848358512800d486ee349000948830412808d00a4e898009090d545001a0be92de0669
private def o6q8x93 : List Note := unpackNotes 22 583 64 28 581 5 0x20957e04161cee2cc4a907d736d000802601e609b0948d1b415ae76804d84a71191095026100021ad08d58009783eb9b680040486aa2800d301caf1b804ac05f3d358702095026100011726f648009483eb9b680020358511808d504215e68007015488380101825cd00014510c9ee0024c36f1cb214000d6144a003411041d000014a00301a2a0669
private def o6q8x94 : List Note := unpackNotes 19 584 93 28 581 581 0x1a957e041c33b14c9281f5cdb401366990258141b0d489026fb84b0298a3212a04c201726f648240fae6da006b0a2506c405083260000003150dbc723800000e268950261038afc4ea412907d736d0101c876c0000000c342036bf630202a9107021825cd006213321504a2661c7fc000003d9d
private def o6q8x95 : List Note := unpackNotes 19 584 93 28 579 70 0x8510c671b8676299254c052744c1209b34c812c0a0d86d231248a212c0a628c8a1825cd005109990a825f0149d130481ac28941a683f4d93800000062a88c6d458000000e20609734007b59bd4120149d13001c876c0000000c34176bebc00b29745012e91a201bf66e7048416d838000003d9d
private def o6q8x96 : List Note := unpackNotes 19 584 93 28 579 69 0x1a886338dc33b14c9294052744c14181ffd0258141b0d48bb1f6084b0298a3250c12e68050f6b37a824a0293a260a0390ed606c4066a46400000031528d04720000000e206097340052537e4120149d130032ba3f0000000c3408074fa00b29745012e91a201999bc70483cb41f8000003d9d
private def o6q8x97 : List Note := unpackNotes 17 584 64 28 580 69 0x3510c671ac39dc5984a50149d13000a16518e409b0948d0d48921921826c2538864a1825cd000142929bf2001250149d13000a065747c000d88274b1bc0454a3e5357c3824195d1f000340293a260024055ab5804440b2974500025d23440003d60b2c002414188001e9d
private def o6q8x98 : List Note := unpackNotes 15 584 64 28 580 70 0x42832685f61cee2cc254c055220e00242ca31c81361291a1b08a70bed026c2538864509748d1000507ac1658004ae02a9107000a065747c000d2407d49f8022a88d74bcf8e0032ba3e00068055220e00481f527e008aa40e43b580034065b6941e9d
private def o6q8x99 : List Note := unpackNotes 12 584 64 28 580 70 0x9419342fb0e77166128a12e91a2001200bf63a09b0948d0d847eaa4bc136129c4320c420ff00131542ae88004aa12e91a200160f3ae2d000d1407d49f8022a4c9e151dd1c08b41348b280494065b6941e9d
private def o6q8x100 : List Note := unpackNotes 11 584 64 27 580 70 0x10bd53110b0e7716612a614d16c8002402fd8e826c2523435947d589c09b094e2190801de000032204f9300091429a2d90003879d716800692272f858022a34fd2c83811482ad3201cc1
private def o6q8x101 : List Note := unpackNotes 10 584 93 27 580 68 0xd7aa6221c33b14c92a85345b20a070b7c0258141b0dd450f2f612c0a628c8400ef0031f3e9ed04a85345b20076549506823ef3b800000062a96f54bd000000a9d1
private def o6q8x102 : List Note := unpackNotes 10 584 93 27 579 68 0x6bd53110e19d8a6495429a2d9050b5b57812c0a0d86c9e9ccaf0960531464200778005da4154120a68b64008942c20d00fa7ee8000000c546f54bd000000a9d1
private def o6q8x103 : List Note := unpackNotes 10 584 93 27 579 70 0x42e6f225f8676299254c0cee9c8242d6d5e04b028361a8a233528096053146411ad59c040efd8c12033ba72008942c20d05e42450000000c5453da30000000a9d1
private def o6q8x104 : List Note := unpackNotes 10 584 93 27 579 68 0x6b9bc897e19d8a649540cee9c850e768ac12c0a0d86ca0a5b8e096053146411ad59c034830bc12033ba7200d851080d012fc478000000c5453da30000000a9d1
private def o6q8x105 : List Note := unpackNotes 9 584 64 27 580 68 0x6b9bc897b0e7716612a819dd390014660ca4826c25234364d8fb4d826c253886411ad59c00010a124800480cee9c80090d533e2024229ed18054d1
private def o6q8x106 : List Note := unpackNotes 9 584 64 27 579 69 0xeb6746dcb0e7716612bc0d5240c009198329209b0948d0d69e6785604d84a710c80919d6000047c12c000901aa4818002968f7c02420e8efd054d1
private def o6q8x107 : List Note := unpackNotes 9 584 64 27 579 68 0x96ce8db961cee2cc255024675800489f411b04d84a4686ca13508404d84a710c82a608200009709df000901233ac0001e32ec402420e8efd054d1
private def o6q8x108 : List Note := unpackNotes 8 584 93 27 580 69 0x3ab035eff86762992578943b708913e823612c0a0d86b55cdfd084b0298a320a35c31016ba8b4090943b70893b50e6400000a5f1
private def o6q8x109 : List Note := unpackNotes 8 584 93 27 579 68 0x4ac0d7bfe19d8a6495428d70c490b9678612c0a0d86aafc4cf9096053146407d66da00cfbc64120a35c3102aad90400000a5f1
private def o6q8x110 : List Note := unpackNotes 6 584 93 27 580 68 0x35606bdff0cec5324aa146b86229920cdf0960506c3471bcf7425814c51901f59b68d0fc426c00000a5fd
private def o6q8x111 : List Note := unpackNotes 5 584 64 27 580 68 0x25606bdfd873b8b309540facdb400a57ee1f41361291a1a9791237c136129c43a004c3c452fd
private def o6q8x112 : List Note := unpackNotes 4 585 93 27 580 3 0x6581af7fc33b14c894814ff5f88aaaf1304b028360d12f3556084b02ad319
private def o6q8x113 : List Note := unpackNotes 4 585 93 27 579 68 0x4ac0d7bfe19d8a644a082bdc803fbff88258141b068f3556084b02ad319
private def o6q8x114 : List Note := unpackNotes 4 585 93 27 579 68 0x6aa09b9ee19d8a644a042458603fbff88258141b068f3556084b02ad319
private def o6q8x115 : List Note := unpackNotes 4 585 93 27 579 68 0x6a743948e19d8a644a0167f2503fbff88258141b068f3556084b02ad319
private def o6q8x116 : List Note := unpackNotes 4 585 93 27 579 68 0x4a743948e19d8a644a105471601c47310258141b068f3556084b02ad319
private def o6q8x117 : List Note := unpackNotes 4 585 93 27 579 68 0x6a2e8ed9e19d8a644a079f23801c47310258141b068f3556084b02ad319
private def o6q8x118 : List Note := unpackNotes 4 585 93 26 579 68 0x6b7dad9dc33b14c894195f7740e2398812c0a0d834f3556084b02ad319
private def o6q8x119 : List Note := unpackNotes 4 585 93 26 579 67 0x2b7dad9dc33b14c894195f774215730c12c0a0d834a686ff84b02ad319
private def o6q8x120 : List Note := unpackNotes 4 585 93 26 579 68 0x4b7dad9dc33b14c8943c664a80be5c0412c0a0d834a686ff84b02ad319
private def o6q8x121 : List Note := unpackNotes 4 585 93 26 579 68 0x68ce7205c33b14c8946f689b40be5c0412c0a0d834a686ff84b02ad319
private def o6q8x122 : List Note := unpackNotes 4 585 93 26 579 67 0x28ce7205c33b14c8946f689b4230c1a212c0a0d83449ed9804b02ad319
private def o6q8x123 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991292f36df0d12b0a0960506c1a49ed9804b02ad319
private def o6q8x124 : List Note := unpackNotes 4 585 93 25 579 68 0x499ce40b86762991296b353c07c0b038960506c1a49ed9804b02ad319
private def o6q8x125 : List Note := unpackNotes 4 585 93 25 579 67 0x299ce40b86762991296b353c04e619a8960506c1a3318e384b02ad319
private def o6q8x126 : List Note := unpackNotes 3 585 64 25 580 67 0x14ce720561cee2cc1296b353c00245f40b0034d25
private def o6q8x127 : List Note := unpackNotes 3 585 64 25 579 68 0x491d8a1ec39dc59825257108c0005f40b0034d25
private def o6q8x128 : List Note := unpackNotes 3 585 64 24 579 68 0x9062605b0e77166094a90f420005f40b0034d25
private def o6q8x129 : List Note := unpackNotes 3 585 64 23 579 68 0x12b0aa7cc39dc598252236fc0005f40b0034d25
private def o6q8x130 : List Note := unpackNotes 2 8 64 24 580 68 0x266730cd9873b8b30502fa05801a692
private def o6q8x131 : List Note := unpackNotes 1 8 28 24 3 579 0x4cc638ec33b1f2a6
def plan6q8 : List Round := [(10,o6q8x0),(61,o6q8x1),(119,o6q8x2),(348,o6q8x3),(543,o6q8x4),(1166,o6q8x5),(2947,o6q8x6),(3848,o6q8x7),(7809,o6q8x8),(11774,o6q8x9),(14245,o6q8x10),(20332,o6q8x11),(32877,o6q8x12),(50489,o6q8x13),(57691,o6q8x14),(83963,o6q8x15),(105882,o6q8x16),(118326,o6q8x17),(162292,o6q8x18),(197743,o6q8x19),(261426,o6q8x20),(368872,o6q8x21),(433585,o6q8x22),(468962,o6q8x23),(546165,o6q8x24),(588159,o6q8x25),(679364,o6q8x26),(1083936,o6q8x27),(1227083,o6q8x28),(1467814,o6q8x29),(1555421,o6q8x30),(2053685,o6q8x31),(2166190,o6q8x32),(2531555,o6q8x33),(2941299,o6q8x34),(3240818,o6q8x35),(3732271,o6q8x36),(4277607,o6q8x37),(4472013,o6q8x38),(5545264,o6q8x39),(5781200,o6q8x40),(6275577,o6q8x41),(6534330,o6q8x42),(8258831,o6q8x43),(10304056,o6q8x44),(11063491,o6q8x45),(11458577,o6q8x46),(12280398,o6q8x47),(13595036,o6q8x48),(14055844,o6q8x49),(16538025,o6q8x50),(18176960,o6q8x51),(19934794,o6q8x52),(21817143,o6q8x53),(22473252,o6q8x54),(24530581,o6q8x55),(25978498,o6q8x56),(26726033,o6q8x57),(30708545,o6q8x58),(37011975,o6q8x59),(38978966,o6q8x60),(39991354,o6q8x61),(42075163,o6q8x62),(50015053,o6q8x63),(53741324,o6q8x64),(60409697,o6q8x65),(61814515,o6q8x66),(64697512,o6q8x67),(69209634,o6q8x68),(75588028,o6q8x69),(80653661,o6q8x70),(85969737,o6q8x71),(89656928,o6q8x72),(95408521,o6q8x73),(103502487,o6q8x74),(107737340,o6q8x75),(116595554,o6q8x76),(128423603,o6q8x77),(130893217,o6q8x78),(143779788,o6q8x79),(146467188,o6q8x80),(154755766,o6q8x81),(160473625,o6q8x82),(169345680,o6q8x83),(181741270,o6q8x84),(188188231,o6q8x85),(191475284,o6q8x86),(198178383,o6q8x87),(219346552,o6q8x88),(234371394,o6q8x89),(242166869,o6q8x90),(258339575,o6q8x91),(266723142,o6q8x92),(279679019,o6q8x93),(307000902,o6q8x94),(311742141,o6q8x95),(356925699,o6q8x96),(373025107,o6q8x97),(401060175,o6q8x98),(418622279,o6q8x99),(436754938,o6q8x100),(442928057,o6q8x101),(461840496,o6q8x102),(494699149,o6q8x103),(515237580,o6q8x104),(536408990,o6q8x105),(543609010,o6q8x106),(565644440,o6q8x107),(588343089,o6q8x108),(603850478,o6q8x109),(611718133,o6q8x110),(660550758,o6q8x111),(703429984,o6q8x112),(712250315,o6q8x113),(730139562,o6q8x114),(757602647,o6q8x115),(785833279,o6q8x116),(795416501,o6q8x117),(854769496,o6q8x118),(875272801,o6q8x119),(906716613,o6q8x120),(949950439,o6q8x121),(1006145595,o6q8x122),(1052867449,o6q8x123),(1113536148,o6q8x124),(1163928766,o6q8x125),(1202831123,o6q8x126),(1242700611,o6q8x127),(1269825410,o6q8x128),(1325404700,o6q8x129),(1368271485,o6q8x130),(1397421386,o6q8x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
private def o71q8x0 : List Note := unpackNotes 2 71 0 2 2 2 0x92e94
private def o71q8x1 : List Note := unpackNotes 15 582 69 68 68 68 0x95d5d01c1c865000000000001e9752a81
private def o71q8x2 : List Note := unpackNotes 28 582 70 70 582 70 0xd05b9651410c141028205040a0817b02fa286141028205045e081411aee1b2000143000000001830500108ba8281
private def o71q8x3 : List Note := unpackNotes 40 582 71 71 583 582 0x1681c7b59010022f021bc18e214180400801002004008011ceb26a4005e000000a0c0000005444c8100c0c028302008020080200802008020089d2175
private def o71q8x4 : List Note := unpackNotes 44 582 72 72 584 582 0x1680cfd49a01001178080080080084f818a105030040040040047336aee2002f01800140c00000000390a4005e0000c000a06000000224ab22b2820084848200a94175
private def o71q8x5 : List Note := unpackNotes 44 583 73 73 584 582 0xa406bf6562010010011780800800800800800857858806008e6ad26ad0000bc00000600501800003911ce2000178005018000003000032248a4090480b2500d2a22bf90ce9
private def o71q8x6 : List Note := unpackNotes 44 584 74 75 584 582 0x5202e0f8d21578588030045e0200200200200200200200200239ab2a6b480005e00000000000c0e420cad0000bc000000140300000422200c71112c0120140309012535743db1
private def o71q8x7 : List Note := unpackNotes 44 584 75 76 584 579 0x1497942420100100300200215e16200a00c010010010010010010ab37b7220000a00c00000000000018004fcb48000000000000001401801103f15a22004812014cca8a5e5
private def o71q8x8 : List Note := unpackNotes 44 585 76 77 584 582 0x1480a56e59422010010011780857858800c010010010010010011cd5922d2940000602f00000500300000001c86ce7220000500302f000c000000000054841f62d221002404800500306649a2a309
private def o71q8x9 : List Note := unpackNotes 44 585 76 77 584 582 0x5202e1fe251a8040040045e0200200200200215e162003004004735694f9690000bc00000c00000007223da5280005e00000a00600003000001d0918f9c88240028018b2500184a03457e2256b39
private def o71q8x10 : List Note := unpackNotes 44 585 77 78 584 582 0x2daf446e2422958800a0030045e0200200200200200200200200200239ab384dc52002f000000000018000a003001c893f4b4800bc0000005001800000000c0321221992941202c240480d31b294c7b89
private def o71q8x11 : List Note := unpackNotes 44 585 77 79 584 579 0x4c35e1c452010010af0b1000a0030040040040040040040040042ac887c49400050018000000000000c00000dff714800000000000000500180006001223dd2d209002404806301d55bbbd
private def o71q8x12 : List Note := unpackNotes 44 585 78 79 584 579 0x53bfcf0a29008008578588005000c010010010010010010010010ab30bec3a800000014003000000000c000010fb44940005000c00000000000000180048db738a41200480900c6f4aa883f1
private def o71q8x13 : List Note := unpackNotes 44 586 78 80 584 582 0x5a02794fe5883a0100117d780018b10005000c010010010010010010010011cd593b9cf12002f0000140030000000000000ce4308ec3a8000301780000a0018000000000111510b344841500240240258d1d89a619
private def o71q8x14 : List Note := unpackNotes 44 586 79 80 584 582 0x1680a2a7c559044020022f010010010af0003162000a000c010010010010011cd59e4dbcb50000032f00001400180000000003913afa789001780000600000000004484600cc38842004804803382aace2641
private def o71q8x15 : List Note := unpackNotes 44 586 79 81 584 582 0x29013271e4e90d4020020022f010010010010010af0b10003004004735645438aba0001780000018000140018000001c87916f2d40002f00014001800000003000001d09138ba7890240592800184a034561ba32fe671
private def o71q8x16 : List Note := unpackNotes 44 586 79 81 584 582 0x2daf3f9fff450a56200050006008bc04004004004004004004004004004735664d7c9da002f000000000003000028003001c88a671574005e0000000028003000000006019091e21bcb5024058480014001812034c6cb1bcdf6c1
private def o71q8x17 : List Note := unpackNotes 44 586 80 81 584 579 0x51c671c72148040042bc2c4000a0006008008008008008008008008559fccdfd2400014000c0000000000001800003261b27680000000000000014000c0000c002489d68aba048012012018edc66c0a6f5
private def o71q8x18 : List Note := unpackNotes 44 586 80 82 584 579 0x130c2f0c4429008008578588000a00060080080080080080080080085591c4f1c7a00000000a00060000000003000003f8fbfa4800014000c00000000000000030009191ed93b40900240240318d347d60729
private def o71q8x19 : List Note := unpackNotes 44 586 81 82 584 579 0x13b69ddb5a148040042bc2c400050001802002002002002002002002156617fb0c5400000001400060000000003000004709a38f40000000140006000000000000c00247ed33fa281200480480635ec8d69b75d
private def o71q8x20 : List Note := unpackNotes 44 586 81 82 584 582 0x29014e8be74720c8040042bc5f62000180200200200200200200200239ab3b66ddb6200017800050001800000000039185d6c315000000c05e000140006000000000054648dcb471c8320048048043bc42f66c781
private def o71q8x21 : List Note := unpackNotes 44 586 82 83 584 582 0xb404dda9b76ba068040045e0200200200215e0000c58800050000c010010010011cd593a234e8f4005e0000600001400030000000000721db0e76d8800bc00000a0001800006000000000449461519862212801201200aca5a999fa7a9
private def o71q8x22 : List Note := unpackNotes 44 586 82 83 584 582 0x52028246e09210c4020020022f010010010010010010af0b100006008e6acdda3b76c20001780000000300000a0001800003913a134e8f40002f000050000c00000000030000321da7e76d881201202c94000184a88adebbdcabe7dd
private def o71q8x23 : List Note := unpackNotes 44 587 83 83 584 579 0x519d1a33a9062af0b10000a0000c01001001001001001001001001000060042ad0485a0925000000000000300000000140001801bb37376c200000000000005000060000180000273964e8f409004804a000060942bcc6e60c52c11
private def o71q8x24 : List Note := unpackNotes 44 587 83 84 584 582 0xa404a41ad483a82157858800018022f010010010010010010010010011cd5919cba33ad00000050000605e000000000000060391047da09250000bc000000000000140001810888dd799bb6102258024012024a621fd6a96cc59
private def o71q8x25 : List Note := unpackNotes 44 587 83 84 584 579 0x12c2e3585da08402002000060040042bc2c4000140001802002002002002002156520c6a41e400000140001800000000000000300119c1a33ad0000005000060000000000000224116e8249408801200900a663e17871ac8d
private def o71q8x26 : List Note := unpackNotes 44 587 84 84 584 582 0x5a02661066611a054020022f010010af000031620000a00006008008008008008008e6acb0b5cb0bc40000180bc0000000140000c0000000722904f290790000005000035e0000300000000000088e9199d919d481d002401200ed5b76c8baccb5
private def o71q8x27 : List Note := unpackNotes 44 587 84 84 584 582 0x5202a2d8ea2da2008008008bc040040040042bc2c400006008008008e6accc1dccc2440002f000000c0000140000c0000000722c2c72c2f10000bc0000002800018000030000000e8a401ca41e402c9400006094068cecd0ada580ce5
private def o71q8x28 : List Note := unpackNotes 44 587 84 85 584 579 0x12e169ae16e8020020020020020020020020020000300200215e028b5ba8b68800000000018000000002800018000033067330910000000000028000180000180000000584fe585e20094000060940198663eeedbad19
private def o71q8x29 : List Note := unpackNotes 44 587 85 85 584 582 0xb404dc8566e43105a01001178080080080080080080080080085780000ce45c2c32e16e800bc00000000001800001c8a2d4e516d10017800000000000280000c00000c00190cc07c661220161200901a6b4edc584f2ed69
private def o71q8x30 : List Note := unpackNotes 44 587 85 85 584 582 0x2d013a6bb9d3604108042bc000065f62000050000180200200200200200200200200239ab3720f9b90d4005e00000000000000180e45c2b32e16e800bc00000000000088894598ca2da2044009004805390ab99e774d91
private def o71q8x31 : List Note := unpackNotes 45 587 85 85 584 582 0xb405348ae9a46102a01001178080085780000c5880001400006008008008008008008e6ace9ad674d8500000301780000a0000300000000000391b902cdc86a002f00000c00000000000429d198970b7478ce5967c064009004803bd9849c72dcdb9
private def o71q8x32 : List Note := unpackNotes 45 587 85 86 584 579 0x2515c7a8ae640a8040040040040040000300200216616a0000280000c010010010af26912d348ca00000300000000001400006000000001d356ce9b0a00000000c000000000001281d93721a832cb2cf80c8012009008620105f544aded
private def o71q8x33 : List Note := unpackNotes 45 587 86 86 584 579 0x12f8accbe2bd02a0100100100100100000c0080085985a80000a0000180200200215e515c194573a00000300000000000000280000600001348764d23280000000300000000500000c0000000090c448e9b0a0cb2cb36000018190024012010cdff1b2c664e21
private def o71q8x34 : List Note := unpackNotes 46 587 86 86 584 582 0x2d01373cbcdcf390120100117808008008008008598000062d40000500000c010010011cd797c54e5f160800bc000000c0000000000500000c000391456e6515ce800bc00000000300000000500000c000211347e64d2328a257c44c24f30530090cb2cb3600001819002401248cdb028b66d24e4d
private def o71q8x35 : List Note := unpackNotes 46 587 86 86 584 582 0x14809e6e5e79b9a82d008008008bc040040040040040040042dc2e400001b9b3373c8cdcf3d0000bc0000000001800000a000018000722f8a5cbe2c10000bc000000000014000030000018004228acaca2b9d00120094c0a257c4049e60a6012898b35d03b3f52e95
private def o71q8x36 : List Note := unpackNotes 46 587 87 86 584 582 0x5a028c2ef9185e9042010b700000cbee400005000006008008008008008008008008008e6ccf37231e6e72002f000000000000000600000280000372373c4c6e79e800bc000000000000a00000c00011112f894c5f160811002401202895f1012798278000030122584233605520ebd
private def o71q8x37 : List Note := unpackNotes 46 587 87 86 584 582 0x1480a82aa6505574088040040045e0216e172000006008008008008008008e6cd185d3230bda0000001800000a00000d780000000000723cdc3c79b9c80005e00000c00000000000000a00000d484972da2373cf404a632cb2cf80c80120000280000301202895f1091d682c666467eee9
private def o71q8x38 : List Note := unpackNotes 47 587 87 87 584 581 0x129fdf653fc1408804004004004004004000018010010b70b900000a00000c010010b3282a8e50558400000018000000000a00000c0000000046170c8c2f6800000002800003000000c0000000000048a2ed51e6e7202722ab9280405668f5f3e001200900a257d40000183a84eb96d2e1af1d
private def o71q8x39 : List Note := unpackNotes 47 587 87 87 584 582 0x16809a08f33411fa008008bc040040040040040042ec000018bd00000a00000c010011cdb94feef29fe12002f00000000c00000000002800003001c8a0a9b941561001780000000050000060000018000000844615ec8c2f6802895f117091e609e00000c048557250080a91ebe7c0224b528a774c9b4f55
private def o71q8x40 : List Note := unpackNotes 47 587 87 87 584 582 0xa404d92439b248d05201001001178080080080080080080080085d8e468239cd047e80005e000000000003000000a00000c007229fdbe53fc240002f00000000000014000018000006025339ab1282ac223d7cf805c240120144afa80000302479829804a263136e97d8ca8f95
private def o71q8x41 : List Note := unpackNotes 48 587 88 87 584 582 0xa404ebb5d8ebb628190080085d8bef4000006008008008008008008008008e6dcd923d8d924880005e00000000001c8d04698d047e800000030178000000000000a00000600151565620a29fe120548f5f3e01562b0990f62b097002895f50000030247982980488671e86c79756fb9
private def o71q8x42 : List Note := unpackNotes 50 587 88 87 584 582 0x16809eadbb1eadc501a01001178080080080085f80000318200001400000c010010010011cdd9d76af1d76c9001780000180000050000030000000000723648ce364922002f00000000c00000000148746b28d047e8945b2f10354e3430a4a20a3e22901c0c0448f5f3e00c5613a00000631584b8034978a8b4d216d8fed
private def o71q8x43 : List Note := unpackNotes 50 588 88 87 584 582 0x29014d8ce64d8cf2062010010011780800800800800800863864800000c011ce19eadaf1eadc90000bc000000001800000500000300000723aed3e3aed92000178000028000018000000000060000b46c907c6c924462b0990c5612e0232895f108b65e21538d0c292882811480e0601123d7cf8a96fe0eedbe36a9821
private def o71q8x44 : List Note := unpackNotes 50 588 88 87 584 582 0x5202c1829cc182c40858e1920000030045e0200200200200200200200200239c34d8cce4d8cfa00017800000000000000c0e47ab67c7ab7240002f00000000005000003000006a1aa8e51475db240348f5f3e4600000a00000631584c862b097002895f108b65e21538d0c2928828698a79469d95b39859
private def o71q8x45 : List Note := unpackNotes 50 588 88 87 584 582 0x5a02cfc5bccfc5e4054020022f010010c70000063240000280000180200200200200200239c360c13660c16a00000180000050000035e000000000000e49b194c9b19f4005e00000600000000000000280000181882a3dd8f56e48a4a20a4622901c0c02247af9f0062b09d00000318ac25c00a257c422d9788696bb7cddf6d1fd889
private def o71q8x46 : List Note := unpackNotes 51 588 89 87 584 582 0x2d7312c6b98aa02a0100100100100100000600400431c32400002800000c010010010c367e2c633f17d000000c00000000002800000c00000000c1822c60c16a0000001400000600000180000000000006b03789b19f452510525098ae3ea0097c274bc7b80248f5f3e00c5613218ac25c00a257d400000622d97882da536db157fc18bd
private def o71q8x47 : List Note := unpackNotes 51 588 89 87 584 579 0xb9a80f1cd40c80a804004004004004000018010010cb0cd00000a00000300400400431dae61f8d731640000030000000000000014000006000033f15319f8be8000000018000000014000006000000002df54e3060b5149441404c571f90000018048274bc7b80248f5f3e00c5613218ac25c00a257c422d978831cafa1b3c46398f1
private def o71q8x48 : List Note := unpackNotes 51 588 89 87 584 579 0xbfd4271fea1880a804004004004004000018010010cb0cd00000a00000300400400431dcd4018e6a0740000030000000000000014000006000035cc2f1ae62c8000000018000000000002800000c00003516de33f17d149441404c571f50048274bc7b80248f5f3600000300c5613218ac25c00a257c422d978831e9e11b6ca6e9925
private def o71q8x49 : List Note := unpackNotes 52 588 89 88 584 582 0x5a0283fc0641fe0d009008008bc0400400400400432c00000c66800002800000c010010011ce39fea0d8ff50d4005e0000001800000000002800000c000391cd3f98e6a074005e0000000006000000002800000c000311ae5f38d73164144af8822d978939538d0c1494414a4f9f4ba46378867012d2f1ee00911ebe6c00000600c561320c5612e2263e28c03a09861959
private def o71q8x50 : List Note := unpackNotes 52 588 89 89 584 582 0x2d0126d2b393695b40c4020022f010010010010010010010010cf0000018d1000002800000dce5907f7dc83fc22002f00000000000c000000050000018000721fea058ff50d4005e000000000000030000d439a7ab1cd40e831584c818ac25cac0144af88116cbc40a9c686052510503e7d2e80de218c000006049a5e3dc01211ebe7c44d6123e3bd664b598d
private def o71q8x51 : List Note := unpackNotes 52 588 90 87 584 582 0x1480d557471555d440859e1a2000000c0117808008008008008008008008008e72e6d2ad89b4ae200017800000000000003000000a000001b941fde7107f8440002f00000000000280000060001cb8aa6887fa86a04e978f700491ebe7cac0c5613218ac25c00a257c422d97a80000062a71a185251050f9f4ba226af07556100ccd9c1
private def o71q8x52 : List Note := unpackNotes 52 588 90 89 584 582 0x52025d980f1766064044020020022f010cf0d10000006008008008008008008e72caaae762aabaa80000000302f00000000000e44da54713695c40002f000000c00000000000000140000036a1625a0883fc220a9c686052510503e7d2e9586f10ce024d2f1ee00908f5f3e0031584e80000060c5612e00144af88a9ac67f1264fe0fd9f5
private def o71q8x53 : List Note := unpackNotes 54 588 90 88 584 582 0xb40599b9fc666e890040045e0200200200200200219e0000063440000140000030040047396bb30062ecc0e800bc00000001800000280000060000000392aab958aaaeaa0000000a000001af000000000018000000d49b49fe26d2b880144af895916cbc41538d0c14944141f3e9740de219c8529451a36fe1b83047af9f0031584e800000644a7b7c5b441fe0d02d04345982c64fe0fd9fd
private def o71q8x54 : List Note := unpackNotes 55 588 90 88 584 582 0x29016983171a60c740a4020020022f010010010010010010010010d71c999b9cc666e890000bc0000000000030000005000000c00725d97f317660740002f00000000a00000180000000000301c8369d0c55575508f5f3e000000a000001862b0992f31584b800a257c4116cbc41538d0c14944141f3e9740de219c2528a3454240341fc4da5710090a65b9404c4513b8691df05a51
private def o71q8x55 : List Note := unpackNotes 55 588 90 88 584 582 0xb405ccaf5c732be101d008008bf6c00000c6e8000028000006008008008008008008008008e75da60c2c698321001780000000000000000672666e5b199ba2400000180bc000000000000014000003001ca2c65445d981d06f10ce129451a5efe1b83047af9f0031584e800000618ac25c00512be208b65e20a9c6860a4a20a222ba324422aaba880a8532dca0a4e75546df8475a79
private def o71q8x56 : List Note := unpackNotes 59 588 90 89 584 580 0x13cfc0f8f3f05203a010010010000018010010db0dd00000280000060080080080080086b9ccaf3c732be50000000000a0000018000000000000003034c1798d3064200000060000000000000010485ca33374481bc43382528a341fc3706047af9f0018ac2640c5612e00144af88116cbd4000003054e34302928829a132cca85176607402442423102a00971d4050c0532dca024ae055a0000018048827c3ee08e86d55e734dbc5aa1
private def o71q8x57 : List Note := unpackNotes 60 588 90 89 584 582 0x14809f5ea6c7d7aa500d008008008bc040043ac3b400000180200200200200239e73cfc098f3f05a0000000019780000000014000003000000391ccaeec732be50000bc000005000000c000000c000000001c881d97e34c190822d97881538d0c0a4a20a5e3e7d2e80de219c129451a0fe1b83023d7cf800c56132062b0970168af1ccc84666e890155c3788670121188150048750143014cb728092b8156800000601204f87dc0e8ece0179273ddac5
private def o71q8x58 : List Note := unpackNotes 60 588 90 89 584 582 0x2d014816a39205a9a06a010011780800800800800800800877800000c78800001400000300473d67d7a8f1f5eaa4005e000000000300000028000006000000723cfc018f3f05a002f00000000001400000300000030000039041eb6c732be5062b0970178512be2045b2f5000000c1538d0c0a4a20a07cfa5d01bc43382528a341fc3706047af9f01284ea6da04698321009027c3ee2e2a2e4a0100a83788670121188150048750143014cb728690aa05e07f8e261af9
private def o71q8x59 : List Note := unpackNotes 61 588 91 89 584 581 0x77ab7161c56e2c681abc400000a000000c010010010010010010010010010000018010010eb48169b8902d5100000000000018000000000014000001801f5e9fc3ebd5480000000000000a000000c000000c0000002e8e461e7e0b418ac25c002895f1022d97881538d0c0a4a20a07cfa61000000606f10ce094a28d07f0dc1811ebe7c0027401b7a1ccaf9402409f0fb9923f2784988985ff6c00000180883788670121188150048750143014cb72821762cf6c626581b2d
private def o71q8x60 : List Note := unpackNotes 64 588 91 90 584 582 0xf32dc06cc5b80dc81abd400000500000060080080080080080080080080080000060040043bcadc57715b8b2200000050000006000000000003000000000902d271205aa20000000000000006000000000a000000c001ac99f0faf552062b097000512be2022d97880a9c686029288280f9f4c2000000c06f10ce04a514681fc3706023d7cf809527a202879f82d3e2d80a3c013e1f7023f278464345b9a59006a62f468cc00000180de219c445aeb26858a44e3701d4050c02996e504a9817e2cd59161b61
private def o71q8x61 : List Note := unpackNotes 66 588 91 90 585 582 0x1fe5de1418bbc28903540400000500000060040020010008004002001000800400000300100083ecb701a316e037a00000050000006000000000003000000000adc56715b8b220000005000000600000000000000c0000002d7c471205aa2062b097000512be2022d97880a9c686029288280f9f4ba01bc4338129451a07f0dc1808f5f36000000c024bc1890faf5520b6028f004f87dc08fc9e1210f9f4ba02005253c6c100b59817a3466000000c06f10ce05aeb2681489c6e03a80a180532dca062b8fd12d4f8989b95
private def o71q8x62 : List Note := unpackNotes 68 588 91 90 585 579 0x8398b162e3162c740d509000001400000180100080040020010008004002001000000c0040021032ef09cc5de14680000014000001800000000000c000000002dc064c5b80de8000001400000180000000000000300000012c521c56e2c8818ac24c000001800512be2022d97880a9c686029288280f9f4ba01bc4338129451a07f0dc1808f5f3e008e43b844816a882d80a3c013e1f7023f278407cfa5d0005253c02016b302f468dc037886702d759340a44e3701d404fc00000180a65b94085b3e1c50faf54a04241bc433842a1ed8a0d4f8989ba5
private def o71q8x63 : List Note := unpackNotes 71 588 91 89 585 582 0x2d87bab48ec756920814a2200000500000060045e01000800400200100080040020010008e616c58b0b18b1642000000a000000c0bc0000000000000c0001c97784c62ef0a340000014000001817800000000000000060391bd46ac5b80de823d7cd800000302f18ac2640c5612e00144af88116cbc40a9c686052510503e7d2e80de219c129451a720a08528adc591075013f00000060532dca5e86829c82d80a3c027c3ee08fc9e103e7d2e8005253c0402d660bd1a3701bc43382d759346412bd0ecd1205aa201208532dca0215172500805470698de4bc01a0de218c00000181155846edcd042dbcd
private def o71q8x64 : List Note := unpackNotes 75 588 91 89 585 581 0x17e28758fc50f102900400211b08e8000014000001801000800400200100080040021177569178ead24500000050000006000000000000000c00003162bdc62c59080000028000003000000000000000001800e824f62ef0a3411ebe6c0000018018ac2640c5612e00144af88116cbc40a9c686052510503e7d2e80de219c129451a00ad47916e037a0ea027e000000c0a65b9421a0a720b6028f009f0fb823f27840f9f4ba001494f0100b5982f468dc06f10ce0b5d64d328a3be88adc5914c75013f00000060532dca02a2e4a0100ab454b70102027504872f468dc06f10ce0b5d64d021930ab1ae5d3179bfd
private def o71q8x65 : List Note := unpackNotes 78 588 91 89 585 582 0x2d00c6e7f1c8dcfe880e80200117cac00000625a000005000000600400200100080040020010008e64efc50df1f8a1ea002f0000000a000000c0000000000000019c9d5a42e3ab491400000018178000000000003908c993462c59081bc4318000003094a28d2f3f86e0c08f5f3e0031584c818ac25c002895f1022d97881538d0c0a4a20a7283143e8bbc28d0378863000000616bac9a5e52271b81d4050c0532dca10d053905b0147804f87dc11f93c207cfa5d000a4a780805acca44bd5c516e037a06f10c6000000c2d759347c024ba903a80a180a65b947412e1e4090048209f0fb808402d662e3fd0ad8152dc04009d4122229483212f0af705c31
private def o71q8x66 : List Note := unpackNotes 82 588 91 90 585 582 0xa402911c21922384d00d0040020011780400213709c800000180100080040020011cccd1b9fbb2373faa000000000cbc00000280000030000000000723f1432c7e287a80005e00000140000018000000c000000001c8c23be31d5a48a045b2f50000006054e34301494414bc3e7d2e806f10ce04a514681fc3706023d7cf80062b099018ac25c07272659a462c59081f3e9840000018005253c02016b32f17a346e01bc433816bac9a052271b80ea0286014cb72821a0a7205b01478027c3ee6a8564ee45de14681fe855c0000018152dc04004ea092b17a346e01bc433816bac9a00125d480ea0286014cb728e91c0949170744a7e009f0fb8a8246937f116e037201208344320b1006820de219c043a2059bcf0af705c4d
private def o71q8x67 : List Note := unpackNotes 84 588 91 89 585 582 0x148065f82ce4bf05b40c40104804009bc0200100080040020010a38524000000c008e68722383724470a200017800000000018000001ca373f5646e7f540002f00000140000018000000000018000393f1420c7e287a831584c818ac25c05e144afa8000003045b2f102a71a1814944140f9f4ba037886704a514683f86e0c08f5f3e7268b25a8ead24510d053d000000616c051e013e1f72f23f27840f9f4ba001494f0100b5982f468dc06f10ce0b5d64d052271b81d4050ce5ca975d18b1642238129a000000c0e894fc027c3ee5e100b5981fe856c0a96e02004ea0905e8d1b80de219c16bac9a0024ba903a80a190857b762e22ef0a24054b1fe856c3454b7010704846593c0120de219c16bac9a021901ce72fc1f8bdc6d
private def o71q8x68 : List Note := unpackNotes 86 588 92 90 585 581 0x2a278518a27854818a9e1510000014000000c024010d00801a008004002001000000c00429697e0ab897e0b880900120000000000c0000000000a000000600911c138911c28800000000000005000000300000000c00002373ec62373faa062b099018ac25c00144afa80000018116cbc4054e343014944140c087e500e68d4402016b303f86e0c047af9f02ff98143f143d421a0a7205b01478027c3ee047e4f2800000183425144054e34300805acc0bd1a3700de219c0b5d64d029138dc0750143069540e43ab4914238129a000000603a253f004f87dc02016b301fe856c054b7010013a8240bd1a3700de219c0b5d64d00092ea407501433a955e2f43162c8410402d5e0000006080c9e0d2e091c05cec0120ff42b602a5b809115707d22c5e8d1b806f10ce05aeb26804830578a0090874749f4187dbb45c99
private def o71q8x69 : List Note := unpackNotes 83 588 92 89 585 582 0x15704d640000006013180412010034d00802bad4e89e12e289e15a0120000028000001804d604800d0000000000c07297e0a3897e0b88048009bc00000000000000a000000607221d4fa8911c288100b5983f86e0c08f5f3e5e018ac2640c5612e0000005000000302895f1022d97881538d0c0a4a20a17953b53942a439c46e7f542d759341489c6e07501432f0a65ba4000000c43414e416c051e013e1f7047e4f0834251440a9c68602016b305e8d1b9c91830ba1f8a1ea16bac9a0024ba903a80a1978532dd20000006238129203a253f009f0fb80805acc0ff42b6054b701002750482f468dcd54430ed0ead2450b5d651000000312469684818ea02864e14cb7280805acc0193c1a4a4045a28f9e144fe07fa15b02a5b8082ae0fa417a346e2215cd303a862c58e80c82064f0680834923d6e00d041a4a910587dbb45ca5
private def o71q8x70 : List Note := unpackNotes 78 588 92 89 585 582 0x82402000000300da69762e2eb162e30501900000063e0000028000001804809001a68015d544f083144f0ad0270000000c02404800d000000728b2db1897e0b88292882959f4566a0090402d660fe1b83023d7cf800c56132062b097000a257d4000000c116cbc4e57a5165122385102016b305e8d1b9786f10ce0b5d64d052271b81d4050c0532dd2000000621a0a720b6028f009f0fb823f27841a128a2721536f288dcfea802750482f468dcbc37886705aeb28800000180125d481d4050c0532dca11c094901d129f804f87dc0402d6607fa15b394615f143f143d42ae0fa417a346e5e1bc43382d75944000000c234b4240ea028602996e50100b5980327834101168a0f0a27f03fd0ad8eba0e0aa1d5a48a0412794b150000003009043788670108964c2940225966534600c9e0d09048da0a9401218ff42b6022ffb1699434661ccd
private def o71q8x71 : List Note := unpackNotes 70 588 92 89 582 582 0x98120000001806d2b1716d8b1718280c8090000014000000c02630240000030069a00575513c0ec513c2b40246e48e50000003009ac54e34309531f0e401a0805acc1fc3706047af9f0018ac264e480c79912fc171013e1f70958178c401378a9c68602016b305e8d1b80de219c16bac9a0a44e3703a80a180a65ba4000000c43414e4e51932191223851013e1f70100b5981fe856cbc54b701002750482f468dc06f10c6000000616bac9a0024ba903a80a180a65b9432fcd32721536f288dcfea84045a283c289fc0ff42b65e2a5b828000001855c1f482f468dc06f10ce0b5d64d046968481d4050c0532dca02016b329340fb443f143d4698042620e44cf4581fe856c6c54b70500000034290a03e8d94fead60378867192d75934042016b3011e020f44cb4972f05994d188cb6bff81a2e18a1d01
private def o71q8x72 : List Note := unpackNotes 63 588 92 89 581 582 0x4800000a000000601b4ac5c52e2c5c60a03207c00000500000030090120cb2ce8034d0b9280402ba80bff92289e15a0532dca4e2b81568000001804813e1f70942debb401a0805acc17a346e037886705aeb26829138dce4c1c8e512fc17102996e52b387902401204f87dc0402d6607fa15b02a5b808013a82417a346e037886705aeb28800000180125d49cab466ca24470a20532dca02016b32f0327834101168a0f0a27f03fd0ad8152dc14000000c2ae0fa417a346e037886705aeb268234b424e5a091a511b9fd50b4972f05994d1978193c1a0c0213500000030899e8b03fd0ad8152dc0424280fa0a7f56b01bc43382d759340402d6622d3d410687e287a80682064f0680b483855a000000601a08a96e020311987618044109ba8ec046145f1a2e18a1d01
private def o71q8x73 : List Note := unpackNotes 54 588 92 24 581 581 0xcb2d0000000300d482caee058b8c1406414cb7202b81560000003009027c3ec216f5d801b540cc4f8054564cd4144f0ad02996e40e1e40c000000601204f87d8d6742220034f18fc705e8d1b01bc43305aeb2600125d40a6552212fc17102996e4257371a400920cbe0c1e144fc0ff42b40a96e0015707d017a346c06f10cc16baca0000000c234b4207af0400911c288832f8305994d10064f060601098044cf4503fd0ad02a5b820000003121407c0a7f56a03788660b5d64c11ebaa4742277362373faa081bfa9cb96653440193c18a9804268000000c10050b50f1fe8568152dc0088cc3b0804413751d1d92735ab2a6991d35
private def o71q8x74 : List Note := unpackNotes 51 588 92 26 584 582 0x9d7b29da2dc9e34a40940532dc82410c82d0000001806d20a7a09858b8c1406416bac987c1cad65800000180480a65b90486701080069a206627c02ba8750942144f0ad02d75931380c15e40000003009014cb720915f8fac00d0f18fc700ff42b402a5b80024280f80996b653918a232025f82e205aeb262b0a9b9600090832f83016653440064f0601804260044cf4500ff42b402a5b8002428100000000c0a7f56a7245273b8488e14438832f83004dd4748c1e020f000dfd4e02cca68800c9e0c030084d0000001800285a803fd0ad00a96e003448501f0080b33e7010901a08a846e7f540241026ea3a020f0107804241b22c70000003009040327830084821a83c01504241a221ab2a6991d39
private def o71q8x75 : List Note := unpackNotes 44 588 92 26 582 582 0x85332676b93c694812a606f10cc2410c82d0000001806d2169df3058b8c140640a96e00240465928000001804c606f10cc243380840034d059f8fe015d4287e640a2785680a96e00241e52c50000001804d606f10cc2457e3eb003420cbe0c05994d100193c18060109801133d14e450828b097e0b880a96e002442b62b0026f037886604197c18026ea3a01e020f000dfd4e02cca68800c9e0c030084d0000001800285a8b478483a0911c288100c0b4a0614b39740223ffa010a43d782e263b844013751d00f01080000000c883e72080b0b329a20032783048601098018439ffb8c460961d6d
private def o71q8x76 : List Note := unpackNotes 39 588 92 26 580 582 0x4a664ced7278d2902502a5b80090491eb2000000601b48a09780162e30501906010981f1093fe20000006012054b70012083855001a682cfc7f00aea25c71f0513c2b40c021304e0fcbd04000000c0240a96e002434d411003420cbe0c013751d00f0107808c4c3e03b37edce4739265097e0b881804260ac04cbc500240181694052ce5d0088ffe80683fc402bc3c64013751d00f0107808c4c400000003053b78386ea27227824470a201a0c80eec2a0090429672e808223ffa0190057a8c000000c0241026ea3a020f010780641e3b84c460961d71
private def o71q8x77 : List Note := unpackNotes 34 588 92 26 581 582 0x85212039b93c694812a60193c18241247ac8000001806d23128fe858b8c140640f01078243049bb8000001804c60193c18241070aa0034d021a83c015d43eac2c0a2785680f01078240d91638000001804d60193c182434d41100340181694052ce5d0088ffe80683fc402bc3c64a466b053097e0b880f0107802da404004820193c18040302d28d81d19451d09cf7402e157c6d4052ce5d0088ffe844341fe300000018b0d33cd21b136e3308488e14407414829a782000000601a0a41c6f04c460961d75
private def o71q8x78 : List Note := unpackNotes 30 588 92 26 580 581 0x35212039b93c69481280327830041c2ac000000601a90fe66942c5c60a032078083c00d91638000001804803278300d3504400da87d635f00a86164840a2785680f0107802da40600000030090064f061a1e591c001a147f2e2029672e80447ff40341fe200d33cd2348b13ba097e0b8820f010780e8c09432011381d194512139ee80081081050614b39740223ffa021a0ff18000000c1041af3607454f086d6841add9d
private def o71q8x79 : List Note := unpackNotes 27 588 92 26 580 70 0x21450f89ee4f1a5204a9813751d09041c2ac000000601b4898f76e162e30501914111ffd048015ea300000030098c09ba8e84869a8220069a09117ec02b68836fc8144f0ad0a088ffe82423b4150000001804c604dd474a43cb2380034035ad187c558ad88281d19450509cf7400a0420414546b671a097e0b88088ffe848488bf601500f22601211fb118024074651404e7ba20000003243418ead6841adda1
private def o71q8x80 : List Note := unpackNotes 23 588 92 26 581 582 0x4a287c4f7278d290250223ffa09029a782000000601b48ceac86162e30501904e7ba01f0c69ec200000060120447ff4120cfcc2801a682445fb00aca2e49380513c2b409cf7402e06a224c000000c024088ffe86421d7ac0034101ad68c261d5826400f226011175cbdc1637b7044348641a6097e0b881882db38a0250407913000a420a3ced6841a9da5
private def o71q8x81 : List Note := unpackNotes 19 588 92 25 581 70 0x85e9230f7278d290254c1d1945090534f04000000c0369438171858b8c14064503c89802423f62100000030098c1d1945090cfcc2801a68e6b5300156460dd8c144f0ad0a07913002849a1580000006012583a328a1a21d7ac0034917d5a0002424927981ee32b808e76fa228dcf20e980319dd1
private def o71q8x82 : List Note := unpackNotes 18 588 92 25 580 69 0xd7a48c3dc9e34a4094a0e8ca2850cfcc30000000c0352629f7c0b1718280c940f22600a1268560000001804941d19450a21d7ac003620d6bbe0054a54d22d0a27856807913000d233e8000000c0240e8ca2890d6bbe005424927981ee32b800316a00450852e980319dd1
private def o71q8x83 : List Note := unpackNotes 17 588 92 25 580 70 0x4bd2461ee4f1a5204a281e44c01203dbb30000001806c278bd4f0b1718280c8a3dc6570b8e7aa8e0000006012281e44c0120bb9d90034506b5df002a89abc000289e15a0f7195c06418f9000000300901e44c001ad77c00a823455a121b8df50048450852e980319dd1
private def o71q8x84 : List Note := unpackNotes 14 588 92 25 581 70 0x8590dbbb7278d290254c4924f30901edd98000000c036152707c858b8c14064508d1568141b8df300000030095c4924f30905dcec801aa95161e40151409bbc289e15a0468ab400bd1a5000000300909249e622679732e980319df1
private def o71q8x85 : List Note := unpackNotes 11 64 92 25 580 69 0x4b21b776e4f1a5224508d1568049192cb9c000000c1badb16200b171828606f3782013cd3ea6900000030428468ab40248a9ed3606295161e40a6adf0648513c2a42121e723ee9803190dfa
private def o71q8x86 : List Note := unpackNotes 10 588 92 25 580 68 0x6b21b776e4f1a5204aa11a2ad0a2a7b4c8000001806eb4cdfe42c5c60a0321bcde083310b86c000000c025423455a01c21fa003405dd0a00552d633d0fdcf3c1e05
private def o71q8x87 : List Note := unpackNotes 9 588 64 25 580 68 0x1ac86ddd8e67c6ca012a8468ab40050e10fd804036519356205c5e3820190de6f040006de7160201208d1568009249e43800108d633d03fb9f3e0e05
private def o71q8x88 : List Note := unpackNotes 9 588 64 25 579 69 0x3aada4cc8e67c6ca012bc124cc700243843f60100d6a9d8f080b8bc7040320e695800000585a40402409266380022327b0001084892523fb9f3e0e05
private def o71q8x89 : List Note := unpackNotes 8 64 64 25 580 68 0x4ab69332399f1b2824a1cd2b0000148275c62020d2cd5cd602e2f1c10624275c62020c0e69580000803c698800804892523fb9f3e00e82
private def o71q8x90 : List Note := unpackNotes 7 588 64 25 580 69 0x32819d1e8e67c6ca012ac1e69fb001413ae310100d6be592100b8bc70403204eb8c4040340f34fd80124105203fb9f3e0e25
private def o71q8x91 : List Note := unpackNotes 5 64 64 25 580 68 0x4a06747a399f1b2824a0f34fd800128bd1ac8020c60235c817178e0831a0eecf23fb9f3de0e9a
private def o71q8x92 : List Note := unpackNotes 4 588 64 25 580 68 0x25033a3d1ccf8d940255518ae380041820940403538f7a6444ffd6e0e4d
private def o71q8x93 : List Note := unpackNotes 4 588 64 25 579 68 0xd2dfd624733e36500947d736d0008304128080698f7a6444ffd6e0e4d
private def o71q8x94 : List Note := unpackNotes 4 588 64 25 579 67 0x52dfd624733e36500947d736d000486aa18080691a478244ffd6e0e4d
private def o71q8x95 : List Note := unpackNotes 4 588 64 25 579 68 0xd066dca8733e3650094149d13000486aa18080691a478244ffd6e0e4d
private def o71q8x96 : List Note := unpackNotes 4 588 64 24 579 67 0x50cdb950e67c6ca012852744c001ac288c04034f47c6244ffd6e0e4d
private def o71q8x97 : List Note := unpackNotes 4 588 64 23 579 67 0x519b72a1ccf8d94025149d13000721db00201a50636644ffd6e0e4d
private def o71q8x98 : List Note := unpackNotes 4 588 64 23 579 68 0xd6d82581ccf8d94025154883800721db00201a50636644ffd6e0e4d
private def o71q8x99 : List Note := unpackNotes 3 64 349 23 580 68 0x96d8258393c694892473ee8020a0c6cd13fd6c10ea6
private def o71q8x100 : List Note := unpackNotes 2 11 28 23 580 68 0x267e00141c9e34901a2831b344ff5b0726
private def o71q8x101 : List Note := unpackNotes 2 11 28 24 579 2 0x950cb9c7278d2406811fee044ff5b0726
private def o71q8x102 : List Note := unpackNotes 1 11 28 24 3 579 0x26631c7619d8f9740
private def o71q8x103 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x104 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x105 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x106 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x107 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x108 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x109 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x110 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x111 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x112 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x113 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x114 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x115 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x116 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x117 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x118 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x119 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x120 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x121 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x122 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x123 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x124 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x125 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x126 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x127 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x128 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x129 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x130 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
private def o71q8x131 : List Note := unpackNotes 1 11 28 24 579 0 0x6631c7619d8f9740
def plan71q8 : List Round := [(10,o71q8x0),(61,o71q8x1),(119,o71q8x2),(348,o71q8x3),(543,o71q8x4),(1166,o71q8x5),(2947,o71q8x6),(3848,o71q8x7),(7809,o71q8x8),(11774,o71q8x9),(14245,o71q8x10),(20332,o71q8x11),(32877,o71q8x12),(50489,o71q8x13),(57691,o71q8x14),(83963,o71q8x15),(105882,o71q8x16),(118326,o71q8x17),(162292,o71q8x18),(197743,o71q8x19),(261426,o71q8x20),(368872,o71q8x21),(433585,o71q8x22),(468962,o71q8x23),(546165,o71q8x24),(588159,o71q8x25),(679364,o71q8x26),(1083936,o71q8x27),(1227083,o71q8x28),(1467814,o71q8x29),(1555421,o71q8x30),(2053685,o71q8x31),(2166190,o71q8x32),(2531555,o71q8x33),(2941299,o71q8x34),(3240818,o71q8x35),(3732271,o71q8x36),(4277607,o71q8x37),(4472013,o71q8x38),(5545264,o71q8x39),(5781200,o71q8x40),(6275577,o71q8x41),(6534330,o71q8x42),(8258831,o71q8x43),(10304056,o71q8x44),(11063491,o71q8x45),(11458577,o71q8x46),(12280398,o71q8x47),(13595036,o71q8x48),(14055844,o71q8x49),(16538025,o71q8x50),(18176960,o71q8x51),(19934794,o71q8x52),(21817143,o71q8x53),(22473252,o71q8x54),(24530581,o71q8x55),(25978498,o71q8x56),(26726033,o71q8x57),(30708545,o71q8x58),(37011975,o71q8x59),(38978966,o71q8x60),(39991354,o71q8x61),(42075163,o71q8x62),(50015053,o71q8x63),(53741324,o71q8x64),(60409697,o71q8x65),(61814515,o71q8x66),(64697512,o71q8x67),(69209634,o71q8x68),(75588028,o71q8x69),(80653661,o71q8x70),(85969737,o71q8x71),(89656928,o71q8x72),(95408521,o71q8x73),(103502487,o71q8x74),(107737340,o71q8x75),(116595554,o71q8x76),(128423603,o71q8x77),(130893217,o71q8x78),(143779788,o71q8x79),(146467188,o71q8x80),(154755766,o71q8x81),(160473625,o71q8x82),(169345680,o71q8x83),(181741270,o71q8x84),(188188231,o71q8x85),(191475284,o71q8x86),(198178383,o71q8x87),(219346552,o71q8x88),(234371394,o71q8x89),(242166869,o71q8x90),(258339575,o71q8x91),(266723142,o71q8x92),(279679019,o71q8x93),(307000902,o71q8x94),(311742141,o71q8x95),(356925699,o71q8x96),(373025107,o71q8x97),(401060175,o71q8x98),(418622279,o71q8x99),(436754938,o71q8x100),(442928057,o71q8x101),(461840496,o71q8x102),(494699149,o71q8x103),(515237580,o71q8x104),(536408990,o71q8x105),(543609010,o71q8x106),(565644440,o71q8x107),(588343089,o71q8x108),(603850478,o71q8x109),(611718133,o71q8x110),(660550758,o71q8x111),(703429984,o71q8x112),(712250315,o71q8x113),(730139562,o71q8x114),(757602647,o71q8x115),(785833279,o71q8x116),(795416501,o71q8x117),(854769496,o71q8x118),(875272801,o71q8x119),(906716613,o71q8x120),(949950439,o71q8x121),(1006145595,o71q8x122),(1052867449,o71q8x123),(1113536148,o71q8x124),(1163928766,o71q8x125),(1202831123,o71q8x126),(1242700611,o71q8x127),(1269825410,o71q8x128),(1325404700,o71q8x129),(1368271485,o71q8x130),(1397421386,o71q8x131)]
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good6q8 : Segment.Describes 6 13 1330644130 1417710524 5 (result 6 13 plan6q8).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem good71q8 : Segment.Describes 71 13 1330644130 1417710524 5 (result 71 13 plan71q8).2 := by
  apply read_result (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthWindows PrimeFourthWide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem value8 : ones 6697415 (unionWord (result 6 13 plan6q8).2 (result 71 13 plan71q8).2)=6613487 := by decide +kernel
end PrimeFourthUniversal.Cross.Net.Local
namespace PrimeFourthUniversal.Cross.Split87
open Net Net.Local Finset
open scoped Classical
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem actual8 : ((range 6697415).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(1330644130+(13*i+8))+87))).card=6613487 := by
  calc
    _ = _ := Segment.class_count (M:=13) (L:=1330644130) (R:=1417710524) (t:=8) (j:=6) (k:=71) (r:=87) (len:=6697415)
      (by decide) (by decide) good6q8 good71q8 (by decide +kernel) (by intro i h;omega)
      (by decide) (by decide +kernel) (by decide)
    _ = _ := value8
end PrimeFourthUniversal.Cross.Split87
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1.H3 := OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H3_R1_H3_R1.main PrimeFourthUniversal.Cross.Split87.actual6 PrimeFourthUniversal.Cross.Split87.actual7 PrimeFourthUniversal.Cross.Split87.actual8
