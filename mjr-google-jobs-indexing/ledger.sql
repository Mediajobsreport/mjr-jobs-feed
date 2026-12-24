-- Proposed isolated D1 database only; no live binding exists.
-- One atomic INSERT reserves one daily attempt before an external call.
-- An ambiguous call remains consumed and is never automatically retried.
CREATE TABLE IF NOT EXISTS notification_attempts (
  id TEXT PRIMARY KEY,
  url TEXT NOT NULL,
  type TEXT NOT NULL CHECK(type IN ('URL_UPDATED','URL_DELETED')),
  revision TEXT NOT NULL,
  daily_bucket TEXT NOT NULL,
  claimed_at TEXT NOT NULL,
  status TEXT NOT NULL CHECK(status IN ('claimed','accepted','rejected','unknown')),
  http_status INTEGER,
  UNIQUE(url,type,revision)
);
CREATE INDEX IF NOT EXISTS attempt_day ON notification_attempts(daily_bucket);
