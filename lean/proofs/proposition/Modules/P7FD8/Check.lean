-- Pure Init kernel checker for Huber Pascal row pair sums

def buildRevRowAux (n : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    let cur' := Nat.div (Nat.mul cur (Nat.sub n k)) (Nat.add k 1)
    buildRevRowAux n fuel (Nat.add k 1) cur' (cur' :: acc)

def buildRevRow (n : Nat) : List Nat :=
  buildRevRowAux n (Nat.div n 2) 0 1 [1]

def stepPtr (target : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | ci :: cis =>
    match Nat.ble ci target with
    | false => stepPtr target cis
    | true =>
      match Nat.beq ci target with
      | true => none
      | false => some (ci :: cis)

def stepPtrExc (target : Nat) : List Nat → List Nat
  | [] => []
  | ci :: cis =>
    match Nat.ble ci target with
    | false => stepPtrExc target cis
    | true =>
      match Nat.beq ci target with
      | true => cis
      | false => ci :: cis

def checkR_fast (D : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | cr :: rs, ptr =>
    match Nat.ble cr D with
    | true => true
    | false =>
      match stepPtr (Nat.sub cr D) ptr with
      | none => false
      | some ptr' => checkR_fast D rs ptr'

def checkR_exc (excR D : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | cr :: rs, ptr =>
    match Nat.ble cr D with
    | true => true
    | false =>
      match Nat.beq cr excR with
      | true => checkR_fast D rs (stepPtrExc (Nat.sub cr D) ptr)
      | false =>
        match stepPtr (Nat.sub cr D) ptr with
        | none => false
        | some ptr' => checkR_exc excR D rs ptr'

def checkS_fast (cj : Nat) : List Nat → Bool
  | [] => true
  | cs :: rest =>
    match Nat.ble (Nat.mul 2 cs) cj with
    | true => true
    | false =>
      match checkR_fast (Nat.sub cj cs) (cs :: rest) rest with
      | true => checkS_fast cj rest
      | false => false

def checkS_exc (excS excR cj : Nat) : List Nat → Bool
  | [] => true
  | cs :: rest =>
    match Nat.ble (Nat.mul 2 cs) cj with
    | true => true
    | false =>
      match Nat.beq cs excS with
      | true =>
        match checkR_exc excR (Nat.sub cj cs) (cs :: rest) rest with
        | true => checkS_fast cj rest
        | false => false
      | false =>
        match checkR_fast (Nat.sub cj cs) (cs :: rest) rest with
        | true => checkS_exc excS excR cj rest
        | false => false

def checkJ_fast : List Nat → Bool
  | [] => true
  | cj :: rest =>
    match checkS_fast cj rest with
    | true => checkJ_fast rest
    | false => false

def checkJ_exc (excJ excS excR : Nat) : List Nat → Bool
  | [] => true
  | cj :: rest =>
    match Nat.beq cj excJ with
    | true =>
      match checkS_exc excS excR cj rest with
      | true => checkJ_fast rest
      | false => false
    | false =>
      match checkS_fast cj rest with
      | true => checkJ_exc excJ excS excR rest
      | false => false

def expectedSol (n : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if n == 6 then some (0, 1, 2, 3)
  else if n == 7 then some (1, 2, 2, 3)
  else if n == 19 then some (4, 6, 6, 7)
  else if n == 52 then some (16, 19, 20, 21)
  else
    let d := Nat.sqrt (n + 4)
    if 4 ≤ d then
      if n + 4 == d * d then
        let k := (d * d - d - 4) / 2
        some (k - 2, k, k, k + 2)
      else if n + 3 == d * d then
        let k := (d * d - d - 4) / 2
        some (k - 1, k, k + 1, k + 2)
      else if n + 2 == d * d then
        let k := (d * d - d - 2) / 2
        some (k - 1, k, k, k + 1)
      else none
    else none

def getRev (row : List Nat) (h k : Nat) : Nat :=
  (row.drop (h - k)).headD 0

def checkRow (n : Nat) : Bool :=
  let row := buildRevRow n
  match expectedSol n with
  | none => checkJ_fast row
  | some (i0, r0, s0, j0) =>
    let h := n / 2
    let ci := getRev row h i0
    let cr := getRev row h r0
    let cs := getRev row h s0
    let cj := getRev row h j0
    (i0 < r0) && (r0 ≤ s0) && (s0 < j0) && (j0 ≤ h) &&
    (r0 - i0 ≤ 3) && (s0 - r0 ≤ 1) && (j0 - s0 ≤ 2) &&
    Nat.beq (Nat.add ci cj) (Nat.add cr cs) &&
    checkJ_exc cj cs cr row

def checkRange : Nat → Nat → Bool
  | _, 0 => true
  | n, k + 1 =>
    match checkRow n with
    | true => checkRange (Nat.add n 1) k
    | false => false

theorem checkRange_sound :
    ∀ {start len : Nat}, checkRange start len = true →
      ∀ n, start ≤ n → n < start + len → checkRow n = true
  | _, 0, _, _, h1, h2 => by omega
  | start, len + 1, h, n, h1, h2 => by
    simp only [checkRange] at h
    cases hc : checkRow start with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      by_cases heq : n = start
      · subst heq; exact hc
      · have h' : checkRange (start + 1) len = true := h
        exact checkRange_sound h' n (by omega) (by omega)
