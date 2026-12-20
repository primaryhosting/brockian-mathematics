import { useEffect, useMemo, useState } from 'react';
import { Helmet } from 'react-helmet';
import { ArrowUpRight } from 'lucide-react';

const source = 'https://github.com/primaryhosting/brockian-mathematics/tree/1a529455609e9211bb97a3993c876329ecf8b595';
const csv = '/labs-data/congruent-triangles.csv';
const title = 'Same counts, different denominators';
const focus = 'focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-ring';
const link = 'inline-flex items-center gap-1 text-primary underline decoration-primary/40 underline-offset-4 hover:decoration-primary ' + focus;
const label = 'font-mono text-[11px] font-medium uppercase tracking-[0.14em] text-muted-foreground';
const card = 'min-w-0 rounded-xl border border-border bg-card';
const copy = 'text-sm leading-relaxed text-muted-foreground';
const digits = 'font-mono tabular-nums [overflow-wrap:anywhere]';
const format = (n: number) => n.toLocaleString('en-US');
const pair = [
  { n: 41, a: 369, b: 800, c: 881, d: 60 },
  { n: 65, a: 65, b: 72, c: 97, d: 6 },
];

function Compare() {
  const [limit, setLimit] = useState(6);
  return (
    <section aria-labelledby="denominator-title" className={card}>
      <div className="grid items-center gap-4 border-b border-border p-4 sm:p-6 md:grid-cols-2 md:gap-10">
        <div>
          <h2 id="denominator-title" className="font-serif text-2xl">How small can the denominator be?</h2>
          <p className={copy + ' mt-2'}>Write all three side lengths over the same positive integer d.
            Move the limit D to see which areas admit any triangle with d ≤ D.</p>
        </div>
        <div>
          <label className="flex items-center justify-between gap-3 text-sm font-medium" htmlFor="limit">
            Denominator limit <span className="font-mono text-xl text-primary">D = {limit}</span>
          </label>
          <input type="range" min="1" max="60" id="limit" value={limit} onChange={e => setLimit(Number(e.target.value))}
            className={'h-9 w-full cursor-pointer accent-primary ' + focus} />
          <div className="grid grid-cols-4 gap-2" role="group" aria-label="Denominator limits">
            {[1, 6, 59, 60].map(x => <button type="button" key={x} onClick={() => setLimit(x)} aria-pressed={limit === x}
              className={'min-h-11 rounded-lg border font-mono text-sm ' + focus + (limit === x
                ? ' border-primary bg-primary text-primary-foreground' : ' border-border hover:bg-muted')}>{x}</button>)}
          </div>
        </div>
      </div>
      <div className="grid divide-y divide-border md:grid-cols-2 md:divide-x md:divide-y-0">
        {pair.map(({ n, a, b, c, d }) => {
          const height = a / d * 13;
          const width = b / d * 13;
          const left = 173 - width / 2;
          const top = 167 - height;
          const sides = [a,b,c].map(i => i + '/' + d);
          const angle = Math.atan2(height, width) * 180 / Math.PI;
          const fits = limit >= d;
          return (
            <figure key={n} className="min-w-0 px-4 py-5 sm:px-6">
              <div className="flex flex-wrap items-center justify-between gap-2">
                <h3 className="font-serif text-2xl">Area {n}</h3>
                <span className={'rounded-md px-2.5 py-1 text-sm font-medium ' + (fits ? 'bg-primary/10 text-primary' : 'bg-muted text-muted-foreground')}>
                  {fits ? 'Within limit' : 'Exceeds limit'}
                </span>
              </div>
              <p className={copy + ' mt-2'}>R₈ = 32 &nbsp; · &nbsp; R₃₂ = 16 &nbsp; · &nbsp; {n} ≡ 17 mod 24</p>
              <svg viewBox="0 0 330 207" className="mx-auto block w-full max-w-sm font-mono text-primary"
                role="img" aria-label={'Right triangle of area ' + n + ' with sides ' + sides.join(', ')}>
                <path d={'M' + left + ' ' + top + 'V167h' + width + 'Z'} stroke="currentColor" fill="currentColor" fillOpacity=".08" strokeWidth="2" />
                <path d={'M' + left + ' 155h12v12'} fill="none" stroke="currentColor" strokeWidth="1.5" />
                <g textAnchor="middle" fill="hsl(var(--foreground))" fontSize="14">
                  <text x={left - 13} y={167 - height/2} transform={'rotate(-90 ' + (left-13) + ' ' + (167-height/2) + ')'}>{sides[0]}</text>
                  <text x="173" y="191">{sides[1]}</text>
                  <text x="173" y={155-height/2} transform={'rotate(' + angle + ' 173 ' + (167-height/2) + ')'}>{sides[2]}</text>
                </g>
              </svg>
              <figcaption className="flex flex-wrap items-center justify-between gap-2 border-t border-border pt-3">
                <span className="text-sm font-medium">Least common denominator</span>
                <span className="font-mono text-2xl text-primary">{d}</span>
              </figcaption>
            </figure>
          );
        })}
      </div>
      <p className="rounded-b-xl border-t border-border bg-primary/5 p-4 text-sm sm:px-6" aria-live="polite">
        {limit < 6 ? 'Neither area is possible under this limit.' : limit < 60
          ? 'Only area 65 fits. Area 41 first becomes possible at D = 60.' : 'Both areas fit at D = 60.'}
        {' '}The drawings use the same scale. Lean rules out every smaller common denominator for each area.
      </p>
    </section>
  );
}

// Every candidate stays below 2^53 here. Square roots are checked by exact squaring.
function count(n: number) {
  let s = n, k = 1;
  for (let i = 2; i*i <= s; ++i) {
    while (s % (i*i) === 0) { k *= i; s /= i*i; }
  }
  const b = s % 2 ? 2 : 4;
  const m = s % 2 ? s : s/2;
  let even = 0, odd = 0;
  const sample: string[] = [];
  for (let z = 0; 8*z*z <= m; z++) {
    for (let y = 0; b*y*y + 8*z*z <= m; y++) {
      const r = m - b*y*y - 8*z*z;
      const x = Math.floor(Math.sqrt(r));
      if (x*x !== r) continue;
      const ways = (x ? 2 : 1) * (y ? 2 : 1) * (z ? 2 : 1);
      if (z % 2) odd += ways;
      else even += ways;
      if (sample.length < 8) sample.push('(' + [x,y,z].join(', ') + ') × ' + ways);
    }
  }
  return { s, k, b, m, even, odd, sample };
}

function gcd(x: bigint, y: bigint) {
  while (y) [x,y] = [y,x%y];
  return x;
}

type Row = { a: bigint; b: bigint; c: bigint; d: bigint };
function readCertificates(data: string) {
  const rows = data.trim().split(/\r?\n/);
  if (rows.shift() !== 's,a,b,c,d' || rows.length !== 17217) throw Error('Unexpected certificate file');
  const map = new Map<number, Row>();
  for (const row of rows) {
    if (!/^\d+,\d+,\d+,\d+,\d+$/.test(row)) throw Error('Invalid row');
    const [s,a,b,c,d] = row.split(',').map(BigInt);
    if (!a || !b || !c || !d || !s || s > BigInt(1000000) || map.has(Number(s)) ||
        a*a + b*b !== c*c || a*b !== BigInt(2)*s*d*d) throw Error('Certificate failed');
    map.set(Number(s), { a,b,c,d });
  }
  return map;
}

function Certificate({ row, k, n }: { row: Row; k: number; n: number }) {
  const g = gcd(BigInt(k), row.d);
  const scale = BigInt(k)/g;
  const [a,b,c] = [row.a,row.b,row.c].map(x => x*scale);
  const d = row.d/g;
  const proven = [34,41,65].includes(n);
  return (
    <div className="min-w-0 space-y-3">
      <h3 className="font-serif text-2xl">Triangle of area {format(n)}</h3>
      <p className={copy}>{k > 1 ? 'Multiply the three sides of the squarefree example by ' + k + '. No minimum is asserted for this scaled triangle.'
        : proven ? 'Lean proves this is the smallest common denominator.'
        : d <= BigInt(1000000) ? 'The bounded search found this minimum computationally.'
        : 'This certificate exceeds the search limit of one million. Its denominator may be reducible by choosing a different triangle.'}</p>
      <dl className="space-y-2 border-y border-border py-3 text-sm">
        {[a,b,c,d].map((v,i) => <div className="grid grid-cols-[6.5rem_minmax(0,1fr)] gap-2" key={i}>
          <dt className="text-muted-foreground">{['Leg a','Leg b','Hypotenuse c','Common d'][i]}</dt>
          <dd className={digits + ' text-right'}>{v.toString()}{i < 3 && d !== BigInt(1) && '/' + d.toString()}</dd>
        </div>)}
      </dl>
      <p className="text-sm">Exact checks &nbsp; a² + b² = c² &nbsp; · &nbsp; ab / 2 = {format(n)}</p>
      <details className={copy}>
        <summary className={'cursor-pointer font-medium text-foreground ' + focus}>Check the numerators</summary>
        <p className={'mt-2 ' + digits}>{a.toString()}² + {b.toString()}² = {c.toString()}²</p>
        <p className={'mt-2 ' + digits}>{a.toString()} × {b.toString()} = 2 × {n} × {d.toString()}²</p>
      </details>
    </div>
  );
}

// The largest prime factor gives the strongest member of the family of bounds.
function PrimeBound({ s }: { s: number }) {
  if (s < 2) return null;
  let p = s;
  for (let i = 2; i * i <= p; ++i) if (p % i === 0) p /= i;
  const prime = BigInt(p);
  const lhs = prime * prime * prime - prime;
  const rhs = (d: number) => BigInt(4 * s) * BigInt(d) * BigInt(d);
  let lo = 0, hi = p;
  while (lo + 1 < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (rhs(mid) < lhs) lo = mid;
    else hi = mid;
  }
  const exact = p > 2 && lhs === rhs(hi);
  return (
    <div className="border-t border-border bg-primary/5 px-4 py-5 sm:px-6">
      <h3 className="font-serif text-xl">A lower bound for squarefree area {format(s)}</h3>
      <p className={copy + ' mt-2'}>Any common denominator D for this squarefree area satisfies
        {' '}p³ − p ≤ 4sD² for every prime p dividing s. The largest prime factor is {format(p)}.</p>
      <p className={digits + ' my-2 text-sm font-medium text-primary'}>{format(p)}³ − {format(p)} ≤ 4 × {format(s)} × D² &nbsp; ⇒ &nbsp; D ≥ {format(hi)}</p>
      <p className={copy}>{exact
        ? 'Equality holds at this value. Our theorem constructs a triangle and proves this is the minimum.'
        : 'This rules out smaller denominators. Try area 34 to see the bound attained exactly.'}</p>
    </div>
  );
}

// These examples use M = K. Every integer product, including the checks of
// the squared side lengths, is evaluated with arbitrary precision.
function constructMinimum(k: number, residue: number) {
  const one = BigInt(1), two = BigInt(2), four = BigInt(4), eight = BigInt(8);
  const K = BigInt(k), c = BigInt(residue);
  const uAt = (t: bigint) => c + eight*t;
  const xAt = (t: bigint) => (four*K)*(four*K)*uAt(t);
  function isPrime(p: bigint) {
    for (let q = two; q*q <= p; q += one) if (p % q === BigInt(0)) return false;
    return p >= two;
  }
  let t = BigInt(0);
  while (!isPrime(one + two*xAt(t))) t += one;
  const u = uAt(t), x = xAt(t), p = one + two*x;
  let b = one, j = u*(one+x);
  for (let q = two; q*q <= j; q += one) {
    while (j % (q*q) === BigInt(0)) { b *= q; j /= q*q; }
  }
  const area = p*j, d = four*K*b;
  const leg = two*x*(x+one), hyp = leg+one;
  const value = p*p*p-p;
  const valid = j % p !== BigInt(0) && b*b*j === u*(one+x) && area % eight === c &&
    p*p + leg*leg === hyp*hyp && p*leg === two*area*d*d && value === four*area*d*d;
  return { t, u, x, p, j, b, area, d, multiplier: d/K, leg, hyp, value, valid };
}

const exact = (value: bigint) => value.toLocaleString('en-US');

function Divisibility() {
  const [k,setK] = useState(5);
  const [residue,setResidue] = useState(6);
  const result = useMemo(() => constructMinimum(k,residue), [k,residue]);
  const { t,u,x,p,b,j,area,d,multiplier,leg,hyp,value } = result;
  const steps = [
    ['First prime in the progression', 't = ' + t + ',  u = ' + residue + ' + 8 × ' + t + ' = ' + u,
      'x = (4 × ' + k + ')² × ' + u + ' = ' + exact(x), 'p = 1 + 2x = ' + exact(p)],
    ['Remove the largest square factor', 'u(1 + x) = b²j',
      exact(u) + ' × ' + exact(x+BigInt(1)) + ' = ' + exact(b) + '² × ' + exact(j),
      's = pj = ' + exact(area) + ',  D = 4Kb = ' + exact(d)],
  ];
  return (
    <section aria-labelledby="divisibility-title" className={card}>
      <div className="grid items-center gap-5 border-b border-border p-4 sm:p-6 lg:grid-cols-[1.4fr_1fr]">
        <div>
          <h2 id="divisibility-title" className="font-serif text-2xl">Choose a divisor of the minimum</h2>
          <p className={copy + ' mt-2'}>Pick a positive integer K and a remainder c modulo 8. We construct a squarefree
            area with that remainder whose smallest common denominator is a multiple of K.</p>
        </div>
        <div className="grid grid-cols-[1fr_1.6fr] gap-3 sm:gap-5">
          <label className="flex min-w-0 flex-col justify-between gap-2 text-sm font-medium" htmlFor="divisor">
            Divisor K
            <select id="divisor" className={'min-h-11 rounded-lg border border-border bg-background px-3 font-mono ' + focus}
              value={k} onChange={e => setK(Number(e.target.value))}>
              {Array.from({length: 12}, (_,i) => <option key={i+1} value={i+1}>{i+1}</option>)}
            </select>
          </label>
          <div className="flex min-w-0 flex-col justify-between gap-2">
            <span className="text-sm font-medium" id="remainder">Remainder c</span>
            <div className="grid grid-cols-3 gap-1.5" role="group" aria-labelledby="remainder">
              {[5,6,7].map(c => <button type="button" key={c} onClick={() => setResidue(c)} aria-pressed={residue === c}
                className={'min-h-11 rounded-lg border font-mono text-sm ' + focus + (residue === c
                  ? ' border-primary bg-primary text-primary-foreground' : ' border-border hover:bg-muted')}>{c}</button>)}
            </div>
          </div>
        </div>
      </div>
      {!result.valid ? <p className="p-5 text-destructive" role="alert">The arithmetic check failed.</p> :
        <div aria-live="polite">
          <div className="grid gap-5 bg-primary/5 p-4 sm:p-6 md:grid-cols-2">
            <div className="min-w-0">
              <p className={label}>Squarefree area s</p>
              <p className={digits + ' mt-2 text-2xl font-medium sm:text-3xl'}>{exact(area)}</p>
              <p className={copy + ' mt-1'}>Remainder {residue} modulo 8 gives R₈ = R₃₂ = 0.</p>
            </div>
            <div className="min-w-0">
              <p className={label}>Least common denominator D</p>
              <p className={digits + ' mt-2 text-2xl font-medium text-primary sm:text-3xl'}>{exact(d)} = {k} × {exact(multiplier)}</p>
              <p className={copy + ' mt-1'}>The minimum itself is divisible by {k}.</p>
            </div>
          </div>
          <div className="grid gap-6 p-4 sm:p-6 md:grid-cols-2">
            <div className="min-w-0">
              <h3 className="font-serif text-xl">A triangle that attains D</h3>
              <dl className="mt-3 space-y-2 text-sm">
                {[p,leg,hyp].map((v,i) => <div key={i} className="flex flex-wrap items-baseline justify-between gap-1 border-b border-border pb-2">
                  <dt className="text-muted-foreground">{['First leg','Second leg','Hypotenuse'][i]}</dt>
                  <dd className={digits}>{v.toString()}/{d.toString()}</dd>
                </div>)}
              </dl>
              <p className={copy + ' mt-3'}>The last two numerators differ by one. The browser checks the right angle and area using exact integers.</p>
            </div>
            <div className="min-w-0">
              <h3 className="font-serif text-xl">Why no smaller denominator works</h3>
              <p className={copy + ' mt-2'}>The prime p = {exact(p)} divides s. Every possible common denominator d must satisfy p³ − p ≤ 4sd². Here the two sides agree exactly at D.</p>
              <p className={digits + ' my-3 rounded-lg bg-muted/60 p-3 text-center text-sm'}>
                p³ − p = 4sD²<br />= {exact(value)}
              </p>
              <p className={copy}>A smaller d would violate the inequality.</p>
            </div>
          </div>
          <details className="border-t border-border px-4 py-4 text-sm sm:px-6">
            <summary className={'cursor-pointer font-medium ' + focus}>Follow the prime construction</summary>
            <p className={copy + ' mt-3'}>Start with t = 0 and increase it until p = 1 + 2(4K)²(c + 8t) is prime. Write u(1 + x) as a square times a squarefree number j.</p>
            <div className="my-4 grid gap-4 md:grid-cols-2">
              {steps.map(([heading,...lines]) => <div key={heading} className="min-w-0">
                <p className="mb-2 font-medium">{heading}</p>
                {lines.map(line => <p key={line} className={digits + ' mt-1 text-xs sm:text-sm'}>{line}</p>)}
              </div>)}
            </div>
            <p className={copy}>Divide the three numerators p, 2x(x + 1) and 2x(x + 1) + 1 by D.
              The prime p divides neither u nor 1 + x, so s = pj stays squarefree.</p>
          </details>
        </div>}
      <p className={copy + ' border-t border-border px-4 py-4 sm:px-6'}>
        The Lean theorem works for every positive K. To force both the area and the minimum above any whole number N,
        use M = K(N + 1) in place of K. These examples take N = 0 and may exceed the one-million limit of the explorer below.
      </p>
    </section>
  );
}

function Explorer() {
  const [draft,setDraft] = useState('41');
  const [n,setN] = useState(41);
  const [rows,setRows] = useState<Map<number, Row> | null>(null);
  const [failed,setFailed] = useState(false);
  const [attempt,setAttempt] = useState(0);
  const [invalid,setInvalid] = useState(false);
  useEffect(() => {
    const ac = new AbortController();
    fetch(csv, { signal: ac.signal })
      .then(r => { if (!r.ok) throw Error('Unavailable'); return r.text(); })
      .then(data => { if (!ac.signal.aborted) setRows(readCertificates(data)); })
      .catch(() => { if (!ac.signal.aborted) setFailed(true); });
    return () => ac.abort();
  }, [attempt]);
  function choose(value: number) {
    if (!Number.isInteger(value) || value < 1 || value > 1000000) { setInvalid(true); return; }
    setInvalid(false);
    setDraft(String(value));
    setN(value);
  }
  const { s, k, b, m, even, odd, sample } = useMemo(() => count(n), [n]);
  const row = rows?.get(s);
  const total = even + odd;
  const balanced = even === odd;
  return (
    <section aria-labelledby="area-title" className={card}>
      <div className="flex flex-wrap items-center justify-between gap-3 border-b border-border p-4 sm:p-6">
        <div>
          <h2 id="area-title" className="font-serif text-2xl">Explore another area</h2>
          <p id="area-hint" className={copy}>Enter a whole number from 1 to 1,000,000.</p>
        </div>
        <form className="flex w-full min-w-0 gap-2 sm:w-auto" onSubmit={e => {
          e.preventDefault();
          choose(/^\d+$/.test(draft.trim()) ? Number(draft) : NaN);
        }}>
          <input aria-label="Area" aria-describedby="area-hint" aria-invalid={invalid} inputMode="numeric" value={draft}
            onChange={e => { setInvalid(false); setDraft(e.target.value); }}
            className={'min-h-11 min-w-0 flex-1 rounded-lg border bg-background px-3 font-mono sm:w-40 ' + focus +
              (invalid ? ' border-destructive' : ' border-border')} />
          <button type="submit" className={'min-h-11 rounded-lg bg-primary px-4 text-sm font-medium text-primary-foreground ' + focus}>Check area</button>
        </form>
        {invalid && <p role="alert" className="w-full text-sm text-destructive">Use digits only, from 1 to 1000000. The previous result is shown below.</p>}
        <div className="grid w-full grid-cols-4 gap-2 sm:grid-cols-8" role="group" aria-label="Sample areas">
          {[1,5,34,41,65,157,164,509].map(v => (
            <button key={v} type="button" onClick={() => choose(v)} aria-pressed={n === v}
              className={'min-h-11 rounded-lg border font-mono text-sm ' + focus + (n === v
                ? ' border-primary bg-primary/10 text-primary' : ' border-border hover:bg-muted')}>{v}</button>
          ))}
        </div>
      </div>
      <div className="grid gap-6 p-4 sm:p-6 md:grid-cols-2" aria-live="polite">
        <div className="min-w-0 space-y-3">
          <h3 className="font-serif text-2xl">Counts for {format(n)}</h3>
          <p className={copy}>{k > 1 ? format(n) + ' = ' + k + '² × ' + format(s) + '. Remove the square factor. ' : 'The input is squarefree. '}
            {s % 2 ? 'Use the odd case.' : 'Use the even case and halve the target.'}</p>
          <p className="rounded-lg bg-muted/60 px-3 py-3 text-center font-serif text-xl">
            x² + {b}y² + uz² = {format(m)}<span className="mt-1 block font-sans text-xs text-muted-foreground">u = 8 or 32</span>
          </p>
          <p className={copy}>R₈ counts all ordered integer triples for u = 8, including signs. Its even-z triples correspond to the R₃₂ solutions by halving z.</p>
          {([even,odd]).map((v,i) => <div key={i} className="grid grid-cols-[4rem_1fr_3rem] items-center gap-2 text-sm">
            <span>{i === 0 ? 'Even z' : 'Odd z'}</span>
            <span className="h-2.5 overflow-hidden rounded-sm bg-muted"><span className={'block h-full ' + (i === 0 ? 'bg-primary' : 'bg-foreground/65')}
              style={{ width: 100*v/Math.max(even,odd,1)+'%' }} /></span>
            <span className="text-right font-mono">{v}</span>
          </div>)}
          <p className="font-mono text-sm font-medium text-primary">R₈ = {total} &nbsp; · &nbsp; R₃₂ = {even} &nbsp; · &nbsp; {total} {balanced ? '=' : '≠'} 2 × {even}</p>
          {sample.length > 0 && <details className={copy}>
            <summary className={'cursor-pointer font-medium text-foreground ' + focus}>Inspect triples for u = 8</summary>
            <p className="mt-2">Up to eight triples are shown with nonnegative coordinates. The multiplier counts sign choices. Zero has one sign choice.</p>
            <ul className="mt-2 grid gap-1 font-mono text-xs sm:grid-cols-2">{sample.map(v => <li key={v}>{v}</li>)}</ul>
          </details>}
          {total === 0 && <p className={copy}>Both counts vanish. This always happens for squarefree parts congruent to 5, 6 or 7 modulo 8.</p>}
        </div>
        <div className="min-w-0 border-t border-border pt-5 md:border-l md:border-t-0 md:pl-6 md:pt-0">
          {!balanced ? <><h3 className="font-serif text-2xl">Area excluded</h3>
            <p className={copy + ' mt-3'}>Tunnell proved that a rational right triangle requires R₈ = 2R₃₂ after square factors are removed. The counts disagree, which rules out this area.</p></>
          : failed ? <div role="alert"><p>The triangle file could not be loaded or checked. The counts are still available.</p>
            <button type="button" onClick={() => { setFailed(false); setAttempt(attempt+1); }}
              className={'mt-4 min-h-11 rounded-lg border border-border px-3 text-sm ' + focus}>Retry loading triangles</button></div>
          : !rows ? <p role="status">Checking triangle certificates…</p>
          : row ? <Certificate n={n} k={k} row={row} />
          : <><h3 className="font-serif text-2xl">Count match only</h3>
            <p className={copy + ' mt-3'}>The counts balance. Our collection has no certificate for squarefree area {format(s)}.
              The search covered common denominators through 1,000,000 for that area. Larger denominators may still work.</p></>}
        </div>
      </div>
      {balanced && <PrimeBound s={s} />}
    </section>
  );
}

export default function CongruentNumberLabPage() {
  return (
    <>
      <Helmet>
        <title>{title + ' · Congruent numbers · Riemann Lab'}</title>
        <meta name="description" content="Compare rational right triangles of area 41 and 65. Explore Tunnell’s counts and exact triangle certificates through one million." />
      </Helmet>
      <article className="mx-auto max-w-6xl space-y-8 px-4 pb-14 pt-6 text-foreground sm:space-y-10 sm:px-6 sm:pt-9">
        <header className="max-w-3xl">
          <p className={label}>Riemann Lab · Congruent numbers</p>
          <h1 className="mt-3 font-serif text-4xl leading-tight sm:text-5xl">{title}</h1>
          <p className="mt-4 text-base leading-relaxed text-muted-foreground sm:text-lg">
            Areas 41 and 65 give identical counts in Tunnell’s test and the same remainder modulo 24.
            Yet the smallest common denominator of a rational right triangle is ten times as large for 41 as for 65.
          </p>
        </header>
        <Compare />
        <Divisibility />
        <Explorer />
        <section className="space-y-4" aria-labelledby="coverage-title">
          <h2 id="coverage-title" className="font-serif text-2xl sm:text-3xl">When a count match becomes a triangle</h2>
          <p className="max-w-3xl leading-relaxed text-muted-foreground">
            Through 200, all 73 positive squarefree inputs passing the test have explicit rational triangles.
            Lean checks this finite implication. At larger scales, one can separate balanced counts from verified examples.
          </p>
          <dl className="grid gap-3 sm:grid-cols-3">
            {[['607,926','Squarefree inputs through one million'],['332,712','Inputs with R₈ = 2R₃₂'],['17,217','Squarefree areas with a triangle on file']].map(([v,t]) =>
              <div className={card + ' flex flex-col-reverse justify-end gap-1 p-4 sm:p-5'} key={t}>
                <dt className={copy}>{t}</dt><dd className="font-mono text-2xl text-primary">{v}</dd>
              </div>)}
          </dl>
          <details className={card + ' px-4 py-3 text-sm'}>
            <summary className={'cursor-pointer font-medium ' + focus}>How the search works</summary>
            <p className={copy + ' mt-3'}>For each candidate d, a triangle with sides A/d, B/d, C/d must satisfy
              AB = 2nd² and A² + B² = C². The shorter leg numerator A cannot exceed the square root of 2nd².
              Test the divisors of 2nd² in this range and check for an exact square.</p>
            <p className={copy + ' mt-3'}>The full computation instead uses Euclid’s formula and a Lean-proved bound on its parameters.
              With area and denominator each capped at one million, it finds 17,187 squarefree areas. Another 30 certificates above the denominator cap complete the small cases through 200.
              The 30 additional examples use parameters from Mauro Fiorentini’s table. The search results are computational. Lean proves the denominator minima for 34, 41 and 65 individually.</p>
          </details>
        </section>
        <footer className="space-y-4 border-t border-border pt-6">
          <h2 className="font-serif text-2xl">Evidence and scope</h2>
          <p className={copy + ' max-w-3xl'}>The browser computes counts and checks the triangle file with integer arithmetic. The Lean proofs cover the count algorithm, the bounded search, the 41 and 65 comparison, the minimum divisibility theorem and the finite result through 200.
            This work does not establish the general converse of Tunnell’s criterion or the Birch and Swinnerton-Dyer conjecture.</p>
          <div className="flex flex-wrap gap-x-6 gap-y-3 text-sm">
            <a className={link} href="https://github.com/primaryhosting/brockian-mathematics/blob/main/research/triangle-heights/Riemann_Lab_Triangle_Heights.pdf">Research note (PDF) <ArrowUpRight size={15} /></a>
            <a className={link} href={source}>Lean project <ArrowUpRight size={15} /></a>
            <a className={link} href={source.replace('/tree/', '/blob/') + '/Solution.lean'}>Proofs <ArrowUpRight size={15} /></a>
            <a className={link} href="https://github.com/primaryhosting/brockian-mathematics/tree/main/research/triangle-heights">Data and replay scripts <ArrowUpRight size={15} /></a>
            <a className={link} href={csv} download>Triangle data (CSV)</a>
            <a className={link} href="https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=7">Tunnell’s paper <ArrowUpRight size={15} /></a>
            <a className={link} href="https://www.bitman.name/math/table/29">Fiorentini’s table <ArrowUpRight size={15} /></a>
          </div>
          <p className={copy}>Christopher Brock · Riemann Lab · AI-assisted research</p>
        </footer>
      </article>
    </>
  );
}
