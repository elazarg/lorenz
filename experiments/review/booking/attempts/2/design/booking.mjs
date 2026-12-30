export function quote(binsWords, holdsWords) {
  if (binsWords > 9600 || holdsWords > 128) return null;
  const bins = Math.floor(binsWords / 3);
  const pass = 10 * bins * holdsWords + 78 * bins + 20 * holdsWords + 32;
  return [pass + 4, binsWords + holdsWords + 2 * bins, 1];
}
