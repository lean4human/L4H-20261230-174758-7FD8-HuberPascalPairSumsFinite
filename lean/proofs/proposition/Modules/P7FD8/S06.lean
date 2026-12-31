import P7FD8.Check

private theorem r_755_757 : checkRange 755 3 = true := by decide +kernel
private theorem r_758_760 : checkRange 758 3 = true := by decide +kernel
private theorem r_761_763 : checkRange 761 3 = true := by decide +kernel
private theorem r_764_766 : checkRange 764 3 = true := by decide +kernel
private theorem r_767_769 : checkRange 767 3 = true := by decide +kernel
private theorem r_770_772 : checkRange 770 3 = true := by decide +kernel
private theorem r_773_775 : checkRange 773 3 = true := by decide +kernel
private theorem r_776_778 : checkRange 776 3 = true := by decide +kernel
private theorem r_779_781 : checkRange 779 3 = true := by decide +kernel
private theorem r_782_784 : checkRange 782 3 = true := by decide +kernel
private theorem r_785_787 : checkRange 785 3 = true := by decide +kernel
private theorem r_788_790 : checkRange 788 3 = true := by decide +kernel
private theorem r_791_793 : checkRange 791 3 = true := by decide +kernel
private theorem r_794_796 : checkRange 794 3 = true := by decide +kernel
private theorem r_797_799 : checkRange 797 3 = true := by decide +kernel
private theorem r_800_802 : checkRange 800 3 = true := by decide +kernel
private theorem r_803_805 : checkRange 803 3 = true := by decide +kernel
private theorem r_806_808 : checkRange 806 3 = true := by decide +kernel
private theorem r_809_809 : checkRange 809 1 = true := by decide +kernel

theorem slice_S06 (n : Nat) (h1 : 755 ≤ n) (h2 : n < 810) : checkRow n = true :=
  if h : n < 758 then checkRange_sound r_755_757 n (by omega) (by omega)
  else
  if h : n < 761 then checkRange_sound r_758_760 n (by omega) (by omega)
  else
  if h : n < 764 then checkRange_sound r_761_763 n (by omega) (by omega)
  else
  if h : n < 767 then checkRange_sound r_764_766 n (by omega) (by omega)
  else
  if h : n < 770 then checkRange_sound r_767_769 n (by omega) (by omega)
  else
  if h : n < 773 then checkRange_sound r_770_772 n (by omega) (by omega)
  else
  if h : n < 776 then checkRange_sound r_773_775 n (by omega) (by omega)
  else
  if h : n < 779 then checkRange_sound r_776_778 n (by omega) (by omega)
  else
  if h : n < 782 then checkRange_sound r_779_781 n (by omega) (by omega)
  else
  if h : n < 785 then checkRange_sound r_782_784 n (by omega) (by omega)
  else
  if h : n < 788 then checkRange_sound r_785_787 n (by omega) (by omega)
  else
  if h : n < 791 then checkRange_sound r_788_790 n (by omega) (by omega)
  else
  if h : n < 794 then checkRange_sound r_791_793 n (by omega) (by omega)
  else
  if h : n < 797 then checkRange_sound r_794_796 n (by omega) (by omega)
  else
  if h : n < 800 then checkRange_sound r_797_799 n (by omega) (by omega)
  else
  if h : n < 803 then checkRange_sound r_800_802 n (by omega) (by omega)
  else
  if h : n < 806 then checkRange_sound r_803_805 n (by omega) (by omega)
  else
  if h : n < 809 then checkRange_sound r_806_808 n (by omega) (by omega)
  else
  checkRange_sound r_809_809 n (by omega) (by omega)
