typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_pop(Table *_Nonnull table)
{
    Entry *entry = table->head;
    if (entry != nullptr) {
        table->head = entry->next;
        free(entry->data);
        free(entry);
    }
}

void table_kill(Table *_Nonnull table, Table *_Nonnull second) // error: now->head may point to a freed node of the list of Entry
{
    Table *now = table;
    Entry *entry = now->head;
    if (entry == nullptr) {
        return;
    }
    free(entry->data);
    free(entry);
    now = second;
    free(now);
}
