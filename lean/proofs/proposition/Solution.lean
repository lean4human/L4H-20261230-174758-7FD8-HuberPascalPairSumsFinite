import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import P7FD8.Check
import P7FD8.S01
import P7FD8.S02
import P7FD8.S03
import P7FD8.S04
import P7FD8.S05
import P7FD8.S06
import P7FD8.S07
import P7FD8.S08
import P7FD8.S09
import P7FD8.S10
import P7FD8.S11
import P7FD8.S12

-- Strict monotonicity and row construction

private lemma ble_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have : a ≤ b := by omega
  have : Nat.ble a b = true := Nat.ble_eq.mpr this
  rw [this] at h
  cases h

private lemma beq_false_ne {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  subst heq
  have : Nat.beq a a = true := Nat.beq_eq.mpr rfl
  rw [this] at h
  cases h

private lemma choose_lt_choose_succ {n k : ℕ} (hk : k + 1 ≤ n / 2) :
    n.choose k < n.choose (k + 1) := by
  have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
    have := Nat.choose_succ_right_eq n k
    linarith
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hlt : k + 1 < n - k := by omega
  have hmul : n.choose k * (k + 1) < n.choose k * (n - k) :=
    Nat.mul_lt_mul_of_pos_left hlt hpos
  rw [← h1] at hmul
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

private lemma choose_strictMono_half {n a b : ℕ} (hab : a < b) (hb : b ≤ n / 2) :
    n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) (choose_lt_choose_succ hb)
    · exact choose_lt_choose_succ hb

private lemma choose_inj_half {n a b : ℕ} (ha : a ≤ n / 2) (hb : b ≤ n / 2)
    (heq : n.choose a = n.choose b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd heq (ne_of_lt (choose_strictMono_half h hb))
  · exact h
  · exact absurd heq (ne_of_gt (choose_strictMono_half h ha))

private lemma buildRevRowAux_eq (n : ℕ) :
    ∀ fuel k, k + fuel ≤ n →
      buildRevRowAux n fuel k (n.choose k) ((List.range (k + 1)).reverse.map n.choose) =
        (List.range (k + fuel + 1)).reverse.map n.choose
  | 0, k, _ => by simp [buildRevRowAux]
  | fuel + 1, k, hk => by
    simp only [buildRevRowAux]
    have hcur : Nat.div (Nat.mul (n.choose k) (Nat.sub n k)) (Nat.add k 1) = n.choose (k + 1) := by
      have h1 : n.choose k * (n - k) = n.choose (k + 1) * (k + 1) := by
        have := Nat.choose_succ_right_eq n k
        linarith
      change (n.choose k * (n - k)) / (k + 1) = n.choose (k + 1)
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [hcur]
    have hrange : n.choose (k + 1) :: (List.range (k + 1)).reverse.map n.choose =
        (List.range (k + 1 + 1)).reverse.map n.choose := by
      symm
      rw [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons]
    rw [hrange]
    have hnext := buildRevRowAux_eq n fuel (k + 1) (by omega)
    change buildRevRowAux n fuel (k + 1) (n.choose (k + 1))
      ((List.range (k + 1 + 1)).reverse.map n.choose) = _
    rw [hnext]
    have hidx : k + 1 + fuel + 1 = k + (fuel + 1) + 1 := by omega
    rw [hidx]

private lemma buildRevRow_eq (n : ℕ) :
    buildRevRow n = (List.range (n / 2 + 1)).reverse.map n.choose := by
  unfold buildRevRow
  change buildRevRowAux n (n / 2) 0 1 [1] = _
  have h0 : ([1] : List ℕ) = (List.range 1).reverse.map n.choose := by simp
  have h1 : (1 : ℕ) = n.choose 0 := by simp
  rw [h0, h1]
  simpa using buildRevRowAux_eq n (n / 2) 0 (by omega)

private lemma buildRevRow_length (n : ℕ) : (buildRevRow n).length = n / 2 + 1 := by
  rw [buildRevRow_eq]
  simp

private lemma buildRevRow_getElem {n idx : ℕ} (hidx : idx < (buildRevRow n).length) :
    (buildRevRow n)[idx] = n.choose (n / 2 - idx) := by
  have hlen := buildRevRow_length n
  simp only [buildRevRow_eq, List.getElem_map, List.getElem_reverse, List.length_range,
    List.getElem_range]
  congr 1

private lemma revRange_pairwise_gt (m : ℕ) :
    List.Pairwise (· > ·) (List.range m).reverse := by
  rw [List.pairwise_reverse]
  exact List.pairwise_lt_range

private lemma buildRevRow_pairwise_gt (n : ℕ) :
    List.Pairwise (· > ·) (buildRevRow n) := by
  rw [buildRevRow_eq, List.pairwise_map]
  refine (revRange_pairwise_gt (n / 2 + 1)).imp_of_mem ?_
  intro a b ha hb hab
  rw [List.mem_reverse, List.mem_range] at ha hb
  exact choose_strictMono_half hab (by omega)

private lemma getRev_buildRevRow {n k : ℕ} (hk : k ≤ n / 2) :
    getRev (buildRevRow n) (n / 2) k = n.choose k := by
  unfold getRev
  have hlen := buildRevRow_length n
  have hidx : n / 2 - k < (buildRevRow n).length := by omega
  rw [List.drop_eq_getElem_cons hidx, List.headD_cons, buildRevRow_getElem hidx]
  congr 1
  omega

private lemma getElem_antitone_of_pairwise_gt :
    ∀ {L : List ℕ}, List.Pairwise (· > ·) L →
      ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a ≤ b → L[b] ≤ L[a]
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hpw, 0, 0, _, _, _ => le_refl _
  | x :: xs, hpw, 0, b + 1, _, hb, _ => by
    have hgt := (List.pairwise_cons.mp hpw).1
    have hb' : b < xs.length := Nat.lt_of_succ_lt_succ hb
    exact le_of_lt (hgt xs[b] (List.getElem_mem hb'))
  | x :: xs, hpw, a + 1, 0, _, _, hab => by omega
  | x :: xs, hpw, a + 1, b + 1, ha, hb, hab =>
    getElem_antitone_of_pairwise_gt (List.pairwise_cons.mp hpw).2
      (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (Nat.le_of_succ_le_succ hab)

-- Soundness of stepPtr, checkR, checkS, checkJ

private lemma stepPtr_spec {target : ℕ} :
    ∀ {ptr ptr' : List ℕ}, List.Pairwise (· > ·) ptr →
      stepPtr target ptr = some ptr' →
      target ∉ ptr ∧ List.Pairwise (· > ·) ptr' ∧ ∀ x ∈ ptr, x < target → x ∈ ptr'
  | [], ptr', _, h => by
    simp [stepPtr] at h
    subst h
    simp
  | ci :: cis, ptr', hpw, h => by
    simp only [stepPtr] at h
    have hpw_cis := (List.pairwise_cons.mp hpw).2
    have hgt_cis := (List.pairwise_cons.mp hpw).1
    cases hle : Nat.ble ci target with
    | false =>
      rw [hle] at h
      have hlt : target < ci := ble_false_lt hle
      obtain ⟨hnot, hpw', hmem⟩ := stepPtr_spec hpw_cis h
      refine ⟨?_, hpw', ?_⟩
      · intro hmem0
        rcases List.mem_cons.mp hmem0 with rfl | hc
        · omega
        · exact hnot hc
      · intro x hx hxt
        rcases List.mem_cons.mp hx with rfl | hc
        · omega
        · exact hmem x hc hxt
    | true =>
      rw [hle] at h
      have hci_le : ci ≤ target := Nat.ble_eq.mp hle
      cases heq : Nat.beq ci target with
      | true =>
        rw [heq] at h
        simp at h
      | false =>
        rw [heq] at h
        simp only [Option.some.injEq] at h
        subst h
        have hci_ne : ci ≠ target := beq_false_ne heq
        have hci_lt : ci < target := by omega
        refine ⟨?_, hpw, fun x hx _ => hx⟩
        intro hmem0
        rcases List.mem_cons.mp hmem0 with rfl | hc
        · omega
        · have := hgt_cis target hc
          omega

private lemma stepPtrExc_spec {target : ℕ} :
    ∀ {ptr : List ℕ}, List.Pairwise (· > ·) ptr →
      List.Pairwise (· > ·) (stepPtrExc target ptr) ∧
      ∀ x ∈ ptr, x < target → x ∈ stepPtrExc target ptr
  | [], _ => by simp [stepPtrExc]
  | ci :: cis, hpw => by
    simp only [stepPtrExc]
    have hpw_cis := (List.pairwise_cons.mp hpw).2
    cases hle : Nat.ble ci target with
    | false =>
      have hlt : target < ci := ble_false_lt hle
      obtain ⟨hpw', hmem⟩ := stepPtrExc_spec (target := target) hpw_cis
      refine ⟨hpw', ?_⟩
      intro x hx hxt
      rcases List.mem_cons.mp hx with rfl | hc
      · omega
      · exact hmem x hc hxt
    | true =>
      cases heq : Nat.beq ci target with
      | true =>
        have hci_eq : ci = target := Nat.beq_eq.mp heq
        refine ⟨hpw_cis, ?_⟩
        intro x hx hxt
        rcases List.mem_cons.mp hx with rfl | hc
        · omega
        · exact hc
      | false =>
        exact ⟨hpw, fun x hx _ => hx⟩

private lemma checkR_fast_spec {D : ℕ} (hD : 0 < D) :
    ∀ {rList ptr : List ℕ},
      List.Pairwise (· > ·) rList → List.Pairwise (· > ·) ptr →
      checkR_fast D rList ptr = true →
      ∀ cr ∈ rList, ∀ ci ∈ ptr, 0 < ci → cr ≠ ci + D
  | [], _, _, _, _, _, hcr, _, _, _, _ => by simp at hcr
  | cr0 :: rs, ptr, hpwR, hpwP, hchk, cr, hcr, ci, hci, hpos, heq => by
    simp only [checkR_fast] at hchk
    have hpw_rs := (List.pairwise_cons.mp hpwR).2
    have hgt_rs := (List.pairwise_cons.mp hpwR).1
    have hcr0_gt : D < cr0 := by
      rcases List.mem_cons.mp hcr with rfl | hmem
      · omega
      · have := hgt_rs cr hmem; omega
    have hble : Nat.ble cr0 D = false := by
      cases hb : Nat.ble cr0 D
      · rfl
      · have : cr0 ≤ D := Nat.ble_eq.mp hb
        omega
    rw [hble] at hchk
    cases hstep : stepPtr (Nat.sub cr0 D) ptr with
    | none => rw [hstep] at hchk; simp at hchk
    | some ptr' =>
      rw [hstep] at hchk
      obtain ⟨hnot, hpwP', hkeep⟩ := stepPtr_spec hpwP hstep
      rcases List.mem_cons.mp hcr with rfl | hmem
      · have : Nat.sub cr D = ci := by change cr - D = ci; omega
        rw [this] at hnot
        exact hnot hci
      · have hlt : cr < cr0 := hgt_rs cr hmem
        have hci_lt : ci < Nat.sub cr0 D := by change ci < cr0 - D; omega
        exact checkR_fast_spec hD hpw_rs hpwP' hchk cr hmem ci (hkeep ci hci hci_lt) hpos heq

private lemma checkR_exc_spec {excR D : ℕ} (hD : 0 < D) :
    ∀ {rList ptr : List ℕ},
      List.Pairwise (· > ·) rList → List.Pairwise (· > ·) ptr →
      checkR_exc excR D rList ptr = true →
      ∀ cr ∈ rList, ∀ ci ∈ ptr, 0 < ci → cr = ci + D → cr = excR
  | [], _, _, _, _, _, hcr, _, _, _, _ => by simp at hcr
  | cr0 :: rs, ptr, hpwR, hpwP, hchk, cr, hcr, ci, hci, hpos, heq => by
    simp only [checkR_exc] at hchk
    have hpw_rs := (List.pairwise_cons.mp hpwR).2
    have hgt_rs := (List.pairwise_cons.mp hpwR).1
    have hcr0_gt : D < cr0 := by
      rcases List.mem_cons.mp hcr with rfl | hmem
      · omega
      · have := hgt_rs cr hmem; omega
    have hble : Nat.ble cr0 D = false := by
      cases hb : Nat.ble cr0 D
      · rfl
      · have : cr0 ≤ D := Nat.ble_eq.mp hb
        omega
    rw [hble] at hchk
    cases hbeq : Nat.beq cr0 excR with
    | true =>
      rw [hbeq] at hchk
      have hcr0_eq : cr0 = excR := Nat.beq_eq.mp hbeq
      rcases List.mem_cons.mp hcr with rfl | hmem
      · exact hcr0_eq
      · obtain ⟨hpwP', hkeep⟩ := stepPtrExc_spec (target := Nat.sub cr0 D) hpwP
        have hlt : cr < cr0 := hgt_rs cr hmem
        have hci_lt : ci < Nat.sub cr0 D := by change ci < cr0 - D; omega
        exact absurd heq (checkR_fast_spec hD hpw_rs hpwP' hchk cr hmem ci (hkeep ci hci hci_lt) hpos)
    | false =>
      rw [hbeq] at hchk
      cases hstep : stepPtr (Nat.sub cr0 D) ptr with
      | none => rw [hstep] at hchk; simp at hchk
      | some ptr' =>
        rw [hstep] at hchk
        obtain ⟨hnot, hpwP', hkeep⟩ := stepPtr_spec hpwP hstep
        rcases List.mem_cons.mp hcr with rfl | hmem
        · have : Nat.sub cr D = ci := by change cr - D = ci; omega
          rw [this] at hnot
          exact absurd hci hnot
        · have hlt : cr < cr0 := hgt_rs cr hmem
          have hci_lt : ci < Nat.sub cr0 D := by change ci < cr0 - D; omega
          exact checkR_exc_spec hD hpw_rs hpwP' hchk cr hmem ci (hkeep ci hci hci_lt) hpos heq

private lemma checkS_fast_spec {cj : ℕ} :
    ∀ {sList : List ℕ},
      List.Pairwise (· > ·) sList →
      (∀ x ∈ sList, x < cj) →
      checkS_fast cj sList = true →
      ∀ sIdx rIdx iIdx,
        (hs : sIdx < sList.length) →
        (hr : rIdx < sList.length) →
        sIdx ≤ rIdx → rIdx < iIdx → (hi : iIdx < sList.length) →
        0 < sList[iIdx] →
        sList[iIdx] + cj ≠ sList[rIdx] + sList[sIdx]
  | [], _, _, _, _, _, _, hs, _, _, _, _, _, _ => by simp at hs
  | cs0 :: rest, hpw, hlt_cj, hchk, sIdx, rIdx, iIdx, hs, hr, hsr, hri, hi, hpos, heq => by
    simp only [checkS_fast] at hchk
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    have hcs0_lt : cs0 < cj := hlt_cj cs0 (List.mem_cons_self ..)
    have hcs_le : (cs0 :: rest)[sIdx] ≤ cs0 :=
      getElem_antitone_of_pairwise_gt hpw (Nat.zero_lt_succ _) hs (Nat.zero_le _)
    have hcr_le : (cs0 :: rest)[rIdx] ≤ cs0 :=
      getElem_antitone_of_pairwise_gt hpw (Nat.zero_lt_succ _) hr (Nat.zero_le _)
    have h2cs0 : cj < 2 * cs0 := by omega
    have hble : Nat.ble (Nat.mul 2 cs0) cj = false := by
      cases hb : Nat.ble (Nat.mul 2 cs0) cj
      · rfl
      · have : 2 * cs0 ≤ cj := Nat.ble_eq.mp hb
        omega
    rw [hble] at hchk
    cases hR : checkR_fast (Nat.sub cj cs0) (cs0 :: rest) rest with
    | false => rw [hR] at hchk; simp at hchk
    | true =>
      rw [hR] at hchk
      cases sIdx with
      | zero =>
        cases iIdx with
        | zero => omega
        | succ i' =>
          have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
          have hD : 0 < Nat.sub cj cs0 := by change 0 < cj - cs0; omega
          have heq' : (cs0 :: rest)[rIdx] = rest[i'] + Nat.sub cj cs0 := by
            change (cs0 :: rest)[rIdx] = rest[i'] + (cj - cs0)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            omega
          exact checkR_fast_spec hD hpw hpw_rest hR
            (cs0 :: rest)[rIdx] (List.getElem_mem hr)
            rest[i'] (List.getElem_mem hi')
            (by simpa using hpos) heq'
      | succ s' =>
        cases rIdx with
        | zero => omega
        | succ r' =>
          cases iIdx with
          | zero => omega
          | succ i' =>
            exact checkS_fast_spec hpw_rest (fun x hx => hlt_cj x (List.mem_cons_of_mem _ hx))
              hchk s' r' i' (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hr)
              (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
              (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos) (by simpa using heq)

private lemma checkS_exc_spec {excS excR cj : ℕ} :
    ∀ {sList : List ℕ},
      List.Pairwise (· > ·) sList →
      (∀ x ∈ sList, x < cj) →
      checkS_exc excS excR cj sList = true →
      ∀ sIdx rIdx iIdx,
        (hs : sIdx < sList.length) →
        (hr : rIdx < sList.length) →
        sIdx ≤ rIdx → rIdx < iIdx → (hi : iIdx < sList.length) →
        0 < sList[iIdx] →
        sList[iIdx] + cj = sList[rIdx] + sList[sIdx] →
        sList[sIdx] = excS ∧ sList[rIdx] = excR
  | [], _, _, _, _, _, _, hs, _, _, _, _, _, _ => by simp at hs
  | cs0 :: rest, hpw, hlt_cj, hchk, sIdx, rIdx, iIdx, hs, hr, hsr, hri, hi, hpos, heq => by
    simp only [checkS_exc] at hchk
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    have hcs0_lt : cs0 < cj := hlt_cj cs0 (List.mem_cons_self ..)
    have hcs_le : (cs0 :: rest)[sIdx] ≤ cs0 :=
      getElem_antitone_of_pairwise_gt hpw (Nat.zero_lt_succ _) hs (Nat.zero_le _)
    have hcr_le : (cs0 :: rest)[rIdx] ≤ cs0 :=
      getElem_antitone_of_pairwise_gt hpw (Nat.zero_lt_succ _) hr (Nat.zero_le _)
    have h2cs0 : cj < 2 * cs0 := by omega
    have hble : Nat.ble (Nat.mul 2 cs0) cj = false := by
      cases hb : Nat.ble (Nat.mul 2 cs0) cj
      · rfl
      · have : 2 * cs0 ≤ cj := Nat.ble_eq.mp hb
        omega
    rw [hble] at hchk
    cases hbeq : Nat.beq cs0 excS with
    | true =>
      rw [hbeq] at hchk
      have hcs0_eq : cs0 = excS := Nat.beq_eq.mp hbeq
      cases hR : checkR_exc excR (Nat.sub cj cs0) (cs0 :: rest) rest with
      | false => rw [hR] at hchk; simp at hchk
      | true =>
        rw [hR] at hchk
        cases sIdx with
        | zero =>
          cases iIdx with
          | zero => omega
          | succ i' =>
            have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
            have hD : 0 < Nat.sub cj cs0 := by change 0 < cj - cs0; omega
            have heq' : (cs0 :: rest)[rIdx] = rest[i'] + Nat.sub cj cs0 := by
              change (cs0 :: rest)[rIdx] = rest[i'] + (cj - cs0)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              omega
            refine ⟨by simpa using hcs0_eq, ?_⟩
            exact checkR_exc_spec hD hpw hpw_rest hR
              (cs0 :: rest)[rIdx] (List.getElem_mem hr)
              rest[i'] (List.getElem_mem hi')
              (by simpa using hpos) heq'
        | succ s' =>
          cases rIdx with
          | zero => omega
          | succ r' =>
            cases iIdx with
            | zero => omega
            | succ i' =>
              exact absurd (by simpa using heq)
                (checkS_fast_spec hpw_rest (fun x hx => hlt_cj x (List.mem_cons_of_mem _ hx))
                  hchk s' r' i' (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hr)
                  (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                  (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos))
    | false =>
      rw [hbeq] at hchk
      cases hR : checkR_fast (Nat.sub cj cs0) (cs0 :: rest) rest with
      | false => rw [hR] at hchk; simp at hchk
      | true =>
        rw [hR] at hchk
        cases sIdx with
        | zero =>
          cases iIdx with
          | zero => omega
          | succ i' =>
            have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
            have hD : 0 < Nat.sub cj cs0 := by change 0 < cj - cs0; omega
            have heq' : (cs0 :: rest)[rIdx] = rest[i'] + Nat.sub cj cs0 := by
              change (cs0 :: rest)[rIdx] = rest[i'] + (cj - cs0)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              omega
            exact absurd heq' (checkR_fast_spec hD hpw hpw_rest hR
              (cs0 :: rest)[rIdx] (List.getElem_mem hr)
              rest[i'] (List.getElem_mem hi')
              (by simpa using hpos))
        | succ s' =>
          cases rIdx with
          | zero => omega
          | succ r' =>
            cases iIdx with
            | zero => omega
            | succ i' =>
              exact checkS_exc_spec hpw_rest (fun x hx => hlt_cj x (List.mem_cons_of_mem _ hx))
                hchk s' r' i' (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hr)
                (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos) (by simpa using heq)

private lemma checkJ_fast_spec :
    ∀ {L : List ℕ},
      List.Pairwise (· > ·) L →
      checkJ_fast L = true →
      ∀ jIdx sIdx rIdx iIdx,
        (hj : jIdx < L.length) →
        (hs : sIdx < L.length) →
        (hr : rIdx < L.length) →
        jIdx < sIdx → sIdx ≤ rIdx → rIdx < iIdx → (hi : iIdx < L.length) →
        0 < L[iIdx] →
        L[iIdx] + L[jIdx] ≠ L[rIdx] + L[sIdx]
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hi, _, _ => by simp at hi
  | cj0 :: rest, hpw, hchk, jIdx, sIdx, rIdx, iIdx, hj, hs, hr, hjs, hsr, hri, hi, hpos, heq => by
    simp only [checkJ_fast] at hchk
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    have hgt_rest := (List.pairwise_cons.mp hpw).1
    cases hS : checkS_fast cj0 rest with
    | false => rw [hS] at hchk; simp at hchk
    | true =>
      rw [hS] at hchk
      cases jIdx with
      | zero =>
        cases sIdx with
        | zero => omega
        | succ s' =>
          cases rIdx with
          | zero => omega
          | succ r' =>
            cases iIdx with
            | zero => omega
            | succ i' =>
              exact checkS_fast_spec hpw_rest hgt_rest hS s' r' i'
                (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hr)
                (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos) (by simpa using heq)
      | succ j' =>
        cases sIdx with
        | zero => omega
        | succ s' =>
          cases rIdx with
          | zero => omega
          | succ r' =>
            cases iIdx with
            | zero => omega
            | succ i' =>
              exact checkJ_fast_spec hpw_rest hchk j' s' r' i'
                (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hs)
                (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hjs)
                (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos) (by simpa using heq)

private lemma checkJ_exc_spec {excJ excS excR : ℕ} :
    ∀ {L : List ℕ},
      List.Pairwise (· > ·) L →
      checkJ_exc excJ excS excR L = true →
      ∀ jIdx sIdx rIdx iIdx,
        (hj : jIdx < L.length) →
        (hs : sIdx < L.length) →
        (hr : rIdx < L.length) →
        jIdx < sIdx → sIdx ≤ rIdx → rIdx < iIdx → (hi : iIdx < L.length) →
        0 < L[iIdx] →
        L[iIdx] + L[jIdx] = L[rIdx] + L[sIdx] →
        L[jIdx] = excJ ∧ L[sIdx] = excS ∧ L[rIdx] = excR
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hi, _, _ => by simp at hi
  | cj0 :: rest, hpw, hchk, jIdx, sIdx, rIdx, iIdx, hj, hs, hr, hjs, hsr, hri, hi, hpos, heq => by
    simp only [checkJ_exc] at hchk
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    have hgt_rest := (List.pairwise_cons.mp hpw).1
    cases hbeq : Nat.beq cj0 excJ with
    | true =>
      rw [hbeq] at hchk
      have hcj0_eq : cj0 = excJ := Nat.beq_eq.mp hbeq
      cases hS : checkS_exc excS excR cj0 rest with
      | false => rw [hS] at hchk; simp at hchk
      | true =>
        rw [hS] at hchk
        cases jIdx with
        | zero =>
          cases sIdx with
          | zero => omega
          | succ s' =>
            cases rIdx with
            | zero => omega
            | succ r' =>
              cases iIdx with
              | zero => omega
              | succ i' =>
                refine ⟨by simpa using hcj0_eq, ?_⟩
                exact checkS_exc_spec hpw_rest hgt_rest hS s' r' i'
                  (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hr)
                  (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                  (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos) (by simpa using heq)
        | succ j' =>
          cases sIdx with
          | zero => omega
          | succ s' =>
            cases rIdx with
            | zero => omega
            | succ r' =>
              cases iIdx with
              | zero => omega
              | succ i' =>
                exact absurd (by simpa using heq)
                  (checkJ_fast_spec hpw_rest hchk j' s' r' i'
                    (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hs)
                    (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hjs)
                    (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                    (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos))
    | false =>
      rw [hbeq] at hchk
      cases hS : checkS_fast cj0 rest with
      | false => rw [hS] at hchk; simp at hchk
      | true =>
        rw [hS] at hchk
        cases jIdx with
        | zero =>
          cases sIdx with
          | zero => omega
          | succ s' =>
            cases rIdx with
            | zero => omega
            | succ r' =>
              cases iIdx with
              | zero => omega
              | succ i' =>
                exact absurd (by simpa using heq)
                  (checkS_fast_spec hpw_rest hgt_rest hS s' r' i'
                    (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hr)
                    (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                    (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos))
        | succ j' =>
          cases sIdx with
          | zero => omega
          | succ s' =>
            cases rIdx with
            | zero => omega
            | succ r' =>
              cases iIdx with
              | zero => omega
              | succ i' =>
                exact checkJ_exc_spec hpw_rest hchk j' s' r' i'
                  (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hs)
                  (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hjs)
                  (Nat.le_of_succ_le_succ hsr) (Nat.lt_of_succ_lt_succ hri)
                  (Nat.lt_of_succ_lt_succ hi) (by simpa using hpos) (by simpa using heq)

-- expectedSol ↔ huberRows

private lemma expectedSol_isSome_iff_huberRows (n : ℕ) :
    (expectedSol n).isSome ↔ huberRows n := by
  unfold expectedSol huberRows
  by_cases h6 : n = 6
  · subst h6; simp
  by_cases h7 : n = 7
  · subst h7; simp
  by_cases h19 : n = 19
  · subst h19; simp
  by_cases h52 : n = 52
  · subst h52; simp
  simp only [beq_iff_eq, h6, h7, h19, h52, ↓reduceIte, false_or]
  constructor
  · intro h
    set d := Nat.sqrt (n + 4)
    by_cases hd : 4 ≤ d
    · simp only [hd, ↓reduceIte] at h
      by_cases h4 : n + 4 = d * d
      · exact ⟨d, hd, Or.inl (by nlinarith)⟩
      by_cases h3 : n + 3 = d * d
      · exact ⟨d, hd, Or.inr (Or.inl (by nlinarith))⟩
      by_cases h2 : n + 2 = d * d
      · exact ⟨d, hd, Or.inr (Or.inr (by nlinarith))⟩
      simp [h4, h3, h2] at h
    · simp [hd] at h
  · rintro ⟨d, hd, hsq⟩
    have hsqrt : Nat.sqrt (n + 4) = d := by
      have h1 : d ≤ Nat.sqrt (n + 4) := Nat.le_sqrt.mpr (by rcases hsq with h | h | h <;> nlinarith)
      have h2 : Nat.sqrt (n + 4) < d + 1 := Nat.sqrt_lt'.mpr (by rcases hsq with h | h | h <;> nlinarith)
      omega
    simp only [hsqrt, hd, ↓reduceIte]
    rcases hsq with h4 | h3 | h2
    · have : n + 4 = d * d := by nlinarith
      simp [this]
    · have h4' : n + 4 ≠ d * d := by nlinarith
      have h3' : n + 3 = d * d := by nlinarith
      simp [h4', h3']
    · have h4' : n + 4 ≠ d * d := by nlinarith
      have h3' : n + 3 ≠ d * d := by nlinarith
      have h2' : n + 2 = d * d := by nlinarith
      simp [h4', h3', h2']

-- Cardinality of admissible pairs and pascalPairCount

private lemma card_admissible (m : ℕ) :
    (((Finset.range (m + 1)).product (Finset.range (m + 1))).filter (fun ij => ij.1 ≤ ij.2)).card =
      (m + 2).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hsplit :
        (((Finset.range (m + 2)).product (Finset.range (m + 2))).filter (fun ij => ij.1 ≤ ij.2)) =
        (((Finset.range (m + 1)).product (Finset.range (m + 1))).filter (fun ij => ij.1 ≤ ij.2)) ∪
        ((Finset.range (m + 2)).image (fun i => (i, m + 1))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbm : b = m + 1
        · right; exact ⟨a, ha, rfl, hbm.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨hi, by omega⟩, by omega⟩
    have hdisj : Disjoint
        (((Finset.range (m + 1)).product (Finset.range (m + 1))).filter (fun ij => ij.1 ≤ ij.2))
        ((Finset.range (m + 2)).image (fun i => (i, m + 1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨i, _, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih]
    have hinj : Function.Injective (fun i : ℕ => (i, m + 1)) := fun a b h => (Prod.mk.inj h).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hchoose : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2).choose 1 := by
      rw [Nat.choose_succ_succ, Nat.add_comm]
    rw [hchoose, Nat.choose_one_right]

private lemma collision_from_pair_eq {n : ℕ} {p q : ℕ × ℕ}
    (hp1 : p.1 ≤ p.2) (hp2 : p.2 ≤ n / 2)
    (hq1 : q.1 ≤ q.2) (hq2 : q.2 ≤ n / 2)
    (hne : p ≠ q)
    (heq : n.choose p.1 + n.choose p.2 = n.choose q.1 + n.choose q.2) :
    (p.1 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 < p.2) ∨
    (q.1 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.2 q.2 with hlt | hsame | hgt
  · right
    refine ⟨?_, hp1, hlt⟩
    have h2 : n.choose p.2 < n.choose q.2 := choose_strictMono_half hlt hq2
    have h1 : n.choose q.1 < n.choose p.1 := by omega
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · exact not_lt_of_gt (choose_strictMono_half hlt' (by omega)) h1
    · rw [heq'] at h1; exact lt_irrefl _ h1
  · exfalso
    rw [hsame] at heq
    have h1 : n.choose p.1 = n.choose q.1 := by omega
    have h1' : p.1 = q.1 := choose_inj_half (by omega) (by omega) h1
    exact hne (Prod.ext h1' hsame)
  · left
    refine ⟨?_, hq1, hgt⟩
    have h2 : n.choose q.2 < n.choose p.2 := choose_strictMono_half hgt hp2
    have h1 : n.choose p.1 < n.choose q.1 := by omega
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · exact not_lt_of_gt (choose_strictMono_half hlt' (by omega)) h1
    · rw [heq'] at h1; exact lt_irrefl _ h1

private lemma checkRow_sound (n : ℕ) (hchk : checkRow n = true) :
    (huberRows n → pascalPairCount n + 1 = (n / 2 + 2).choose 2) ∧
    (¬ huberRows n → pascalPairCount n = (n / 2 + 2).choose 2) ∧
    ∀ i r s j : ℕ, i < r → r ≤ s → s < j → j ≤ n / 2 →
      n.choose i + n.choose j = n.choose r + n.choose s →
        r - i ≤ 3 ∧ s - r ≤ 1 ∧ j - s ≤ 2 := by
  unfold checkRow at hchk
  have hiff := expectedSol_isSome_iff_huberRows n
  cases hexp : expectedSol n with
  | none =>
    rw [hexp] at hchk hiff
    have hnot : ¬ huberRows n := by simpa using hiff
    have hnocoll : ∀ i r s j : ℕ, i < r → r ≤ s → s < j → j ≤ n / 2 →
        n.choose i + n.choose j ≠ n.choose r + n.choose s := by
      intro i r s j hir hrs hsj hj
      have hlen := buildRevRow_length n
      have h1 := checkJ_fast_spec (buildRevRow_pairwise_gt n) hchk
        (n / 2 - j) (n / 2 - s) (n / 2 - r) (n / 2 - i)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [buildRevRow_getElem (by omega)]; exact Nat.choose_pos (by omega))
      rw [buildRevRow_getElem, buildRevRow_getElem, buildRevRow_getElem, buildRevRow_getElem] at h1
      have hi' : n / 2 - (n / 2 - i) = i := by omega
      have hj' : n / 2 - (n / 2 - j) = j := by omega
      have hr' : n / 2 - (n / 2 - r) = r := by omega
      have hs' : n / 2 - (n / 2 - s) = s := by omega
      simpa [hi', hj', hr', hs'] using h1
    refine ⟨fun h => absurd h hnot, fun _ => ?_, fun i r s j hir hrs hsj hj heq =>
      absurd heq (hnocoll i r s j hir hrs hsj hj)⟩
    unfold pascalPairCount
    set adm := ((Finset.range (n / 2 + 1)).product (Finset.range (n / 2 + 1))).filter (fun ij => ij.1 ≤ ij.2)
    have hinj : Set.InjOn (fun ij : ℕ × ℕ => n.choose ij.1 + n.choose ij.2) adm := by
      intro p hp q hq heq
      by_contra hne
      simp only [adm, Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp hq
      rcases collision_from_pair_eq hp.2 (by omega) hq.2 (by omega) hne heq with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hnocoll p.1 q.1 q.2 p.2 h1 h2 h3 (by omega) heq
      · exact hnocoll q.1 p.1 p.2 q.2 h1 h2 h3 (by omega) heq.symm
    rw [Finset.card_image_of_injOn hinj]
    exact card_admissible (n / 2)
  | some t =>
    rcases t with ⟨i0, r0, s0, j0⟩
    rw [hexp] at hchk hiff
    have hhub : huberRows n := hiff.mp rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hi0r0, hr0s0⟩, hs0j0⟩, hj0h⟩, hgap1⟩, hgap2⟩, hgap3⟩, hsum0⟩, hjexc⟩
    rw [getRev_buildRevRow (by omega), getRev_buildRevRow (by omega),
      getRev_buildRevRow (by omega), getRev_buildRevRow (by omega)] at hsum0
    rw [getRev_buildRevRow (by omega), getRev_buildRevRow (by omega),
      getRev_buildRevRow (by omega)] at hjexc
    have hsum0' : n.choose i0 + n.choose j0 = n.choose r0 + n.choose s0 := hsum0
    have huniq : ∀ i r s j : ℕ, i < r → r ≤ s → s < j → j ≤ n / 2 →
        n.choose i + n.choose j = n.choose r + n.choose s →
        i = i0 ∧ r = r0 ∧ s = s0 ∧ j = j0 := by
      intro i r s j hir hrs hsj hj heq
      have hlen := buildRevRow_length n
      have h1 := checkJ_exc_spec (buildRevRow_pairwise_gt n) hjexc
        (n / 2 - j) (n / 2 - s) (n / 2 - r) (n / 2 - i)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [buildRevRow_getElem (by omega)]; exact Nat.choose_pos (by omega))
        (by
          rw [buildRevRow_getElem, buildRevRow_getElem, buildRevRow_getElem, buildRevRow_getElem]
          have hi' : n / 2 - (n / 2 - i) = i := by omega
          have hj' : n / 2 - (n / 2 - j) = j := by omega
          have hr' : n / 2 - (n / 2 - r) = r := by omega
          have hs' : n / 2 - (n / 2 - s) = s := by omega
          simpa [hi', hj', hr', hs'] using heq)
      rw [buildRevRow_getElem, buildRevRow_getElem, buildRevRow_getElem] at h1
      have hj' : n / 2 - (n / 2 - j) = j := by omega
      have hs' : n / 2 - (n / 2 - s) = s := by omega
      have hr' : n / 2 - (n / 2 - r) = r := by omega
      rw [hj', hs', hr'] at h1
      have hjeq : j = j0 := choose_inj_half hj hj0h h1.1
      have hseq : s = s0 := choose_inj_half (by omega) (by omega) h1.2.1
      have hreq : r = r0 := choose_inj_half (by omega) (by omega) h1.2.2
      subst hjeq; subst hseq; subst hreq
      have hci : n.choose i = n.choose i0 := by omega
      exact ⟨choose_inj_half (by omega) (by omega) hci, rfl, rfl, rfl⟩
    refine ⟨fun _ => ?_, fun h => absurd hhub h, fun i r s j hir hrs hsj hj heq => ?_⟩
    · unfold pascalPairCount
      set adm := ((Finset.range (n / 2 + 1)).product (Finset.range (n / 2 + 1))).filter (fun ij => ij.1 ≤ ij.2)
      set f : ℕ × ℕ → ℕ := fun ij => n.choose ij.1 + n.choose ij.2
      have hmem1 : (i0, j0) ∈ adm := by
        simp only [adm, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
        omega
      have hmem2 : (r0, s0) ∈ adm.erase (i0, j0) := by
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro h; injection h; omega
        · simp only [adm, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]; omega
      have himg : adm.image f = (adm.erase (i0, j0)).image f := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          by_cases hpeq : p = (i0, j0)
          · subst hpeq
            exact ⟨(r0, s0), hmem2, hsum0'.symm⟩
          · exact ⟨p, Finset.mem_erase.mpr ⟨hpeq, hp⟩, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p, Finset.mem_of_mem_erase hp, rfl⟩
      have hinj : Set.InjOn f (adm.erase (i0, j0)) := by
        intro p hp q hq heq
        by_contra hne
        have hp_ne : p ≠ (i0, j0) := (Finset.mem_erase.mp hp).1
        have hq_ne : q ≠ (i0, j0) := (Finset.mem_erase.mp hq).1
        have hp' := (Finset.mem_erase.mp hp).2
        have hq' := (Finset.mem_erase.mp hq).2
        simp only [adm, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp' hq'
        rcases collision_from_pair_eq hp'.2 (by omega) hq'.2 (by omega) hne heq with
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · obtain ⟨hi', _, _, hj'⟩ := huniq p.1 q.1 q.2 p.2 h1 h2 h3 (by omega) heq
          exact hp_ne (Prod.ext hi' hj')
        · obtain ⟨hi', _, _, hj'⟩ := huniq q.1 p.1 p.2 q.2 h1 h2 h3 (by omega) heq.symm
          exact hq_ne (Prod.ext hi' hj')
      dsimp only
      rw [himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem1]
      have hpos : 0 < adm.card := Finset.card_pos.mpr ⟨(i0, j0), hmem1⟩
      rw [Nat.sub_add_cancel hpos]
      exact card_admissible (n / 2)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := huniq i r s j hir hrs hsj hj heq
      exact ⟨hgap1, hgap2, hgap3⟩

private theorem checkRow_le_1000 (n : ℕ) (hn : n ≤ 1000) : checkRow n = true := by
  by_cases h0 : n < 400
  · exact slice_S01 n (by omega) (by omega)
  by_cases h1 : n < 520
  · exact slice_S02 n (by omega) (by omega)
  by_cases h2 : n < 610
  · exact slice_S03 n (by omega) (by omega)
  by_cases h3 : n < 690
  · exact slice_S04 n (by omega) (by omega)
  by_cases h4 : n < 755
  · exact slice_S05 n (by omega) (by omega)
  by_cases h5 : n < 810
  · exact slice_S06 n (by omega) (by omega)
  by_cases h6 : n < 855
  · exact slice_S07 n (by omega) (by omega)
  by_cases h7 : n < 895
  · exact slice_S08 n (by omega) (by omega)
  by_cases h8 : n < 930
  · exact slice_S09 n (by omega) (by omega)
  by_cases h9 : n < 960
  · exact slice_S10 n (by omega) (by omega)
  by_cases h10 : n < 982
  · exact slice_S11 n (by omega) (by omega)
  exact slice_S12 n (by omega) (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact checkRow_sound n (checkRow_le_1000 n hn)
