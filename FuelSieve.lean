import PrimeCertificate
namespace PowerfulEuclid.Three

def descend (H : ℕ) : ℕ → Frame → Option Frame
  | 0, f => if f.a≤H then some f else none
  | n+1, f => if H<f.a then descend H n (step f) else some f

theorem descend_correct {H : ℕ} (n : ℕ) (f g : Frame) (hit : descend H n f=some g) :
    stop H f=g := by
  induction n generalizing f with
  | zero =>
    simp only [descend] at hit
    split at hit
    next acceptable =>
      have eq := Option.some.inj hit
      rw [stop, dif_neg (by omega),eq]
    next => contradiction
  | succ n ih =>
    simp only [descend] at hit
    split at hit
    next go => rw [stop,dif_pos go]; exact ih _ hit
    next done =>
      have eq := Option.some.inj hit
      rw [stop,dif_neg done,eq]

def frameCheck (H cap : ℕ) (bad : List ℕ) (f : Frame) : Bool :=
  if f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H then
    let z:=f.a^4+f.u^4
    decide (f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z
  else false

theorem frame_test {D H cap : ℕ} (bad : List ℕ) (t : ℕ) :
    maybePowerful D H cap bad t=frameCheck H cap bad (stop H ⟨D^3,t,1,0,1⟩) := by
  unfold frameCheck maybePowerful
  split <;> simp_all [and_assoc]

def fastMaybe (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => true
  | some f => frameCheck H cap bad f

theorem fast_clear {D H cap t : ℕ} (bad : List ℕ) (h : fastMaybe D H cap bad t=false) :
    maybePowerful D H cap bad t=false := by
  cases eq : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => simp [fastMaybe,eq] at h
  | some f => rw [frame_test,descend_correct _ _ _ eq];simpa only [fastMaybe,eq] using h

def quick (z : Triple) : Bool :=
  z.a.ok && z.b.ok && z.c.ok && decide ((z.a.p^3).Coprime (z.b.p^3) ∧
    (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
  !(z.rs.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))

theorem quick_ok (z : Triple) (h : quick z=true) : z.ok=true := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr ⟨first,?_⟩
  have clean : ∀ t∈z.rs, fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad t=false := by
    simpa using rest
  simpa using fun t ht => fast_clear z.bad (clean t ht)
end PowerfulEuclid.Three
