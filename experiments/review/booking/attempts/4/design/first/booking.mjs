export function quote(binsWords, holdsWords) {
  if (binsWords > 9600 || holdsWords > 128) return null;
  const rows = Math.floor(binsWords / 3);
  const pass = 11 * rows * holdsWords + 64 * rows + 32 * holdsWords + 64;
  return [pass + 4, binsWords + holdsWords + 2 * rows, 1];
}
