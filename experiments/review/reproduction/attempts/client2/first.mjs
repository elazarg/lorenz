import { planBatch, openFunded } from './experiments/review/batch/budget.mjs';

export function dispatch({ length, audit, grant, target }, acquire, publish) {
  const budget = { ...grant, source: { ...grant.source }, owner: { ...grant.owner } };
  const plan = planBatch(length, audit.length, budget, target);
  if (plan === null) return null;

  const request = acquire();
  if (request.bytes.length !== length) {
    throw new RangeError('Acquired byte count differs from the planned length');
  }

  const { provider } = plan;
  const worker = openFunded([...audit], provider);
  const { reason, spent } = worker.run(request, budget, publish);
  return { provider, reason, spent, audit: worker.read() };
}
